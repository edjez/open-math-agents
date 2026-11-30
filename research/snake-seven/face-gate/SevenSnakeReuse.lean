import SevenSnakeChunks

/-! Cache exact dead ends at a fixed endpoint, introduced-axis count and depth.
Their proof can be reused for branches with more banned vertices. -/
namespace SevenSnakeReuse

open SevenSnake

def Submask (a b : Nat) : Prop :=
  ∀ i, a.testBit i = true → b.testBit i = true

theorem submask_iff {a b : Nat} : Submask a b ↔ a &&& b = a := by
  constructor
  · intro sub
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases flag : a.testBit i
    · rfl
    · rw [sub i flag]
      rfl
  · intro eq i flag
    have atBit : (a &&& b).testBit i = a.testBit i := congrArg (fun m : Nat => m.testBit i) eq
    simpa [Nat.testBit_and,flag] using atBit

theorem Submask.add {a b : Nat} (sub : Submask a b) (starBits : Nat) :
    Submask (a ||| starBits) (b ||| starBits) := by
  intro i hi
  rw [Nat.testBit_or,Bool.or_eq_true] at hi ⊢
  exact hi.imp (sub i) id

theorem Submask.clear {a b : Nat} (sub : Submask a b) {i : Nat}
    (clear : b.testBit i = false) : a.testBit i = false := by
  cases ha : a.testBit i
  · rfl
  · exact Bool.noConfusion (clear.symm.trans (sub i ha))

/-- When a gate accepts a mask, it also accepts every smaller mask. -/
def AntitoneGate (gate : Gate) : Prop :=
  ∀ k u x a b, Submask a b → gate k (u,x,b) = true → gate k (u,x,a) = true

theorem accept_subset {gate : Gate} (mono : AntitoneGate gate)
    (k u x a b : Nat) (sub : Submask a b) (ok : dfsWith gate k (u,x,b) = true) :
    dfsWith gate k (u,x,a) = true := by
  induction k generalizing u x a b with
  | zero => rfl
  | succ k ih =>
    obtain ⟨kept,continues⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,member,walk⟩ := List.any_eq_true.mp continues
    obtain ⟨i,range,found⟩ := List.mem_filterMap.mp member
    have allowed : b.testBit (x ^^^ 2^i) = false := by
      by_contra no
      have yes := Bool.eq_true_of_not_eq_false no
      simp [yes] at found
    have new := sub.clear allowed
    have value : t = (max u (i+1), x ^^^ 2^i, b ||| SevenSnake.star x) := by
      simpa [allowed] using found.symm
    subst t
    apply Bool.and_eq_true_iff.mpr
    refine ⟨mono _ _ _ _ _ sub kept,List.any_eq_true.mpr ?_⟩
    exact ⟨(max u (i+1), x ^^^ 2^i, a ||| SevenSnake.star x),
      List.mem_filterMap.mpr ⟨i,range,by simp [new]⟩,ih _ _ _ _ (sub.add _) walk⟩

structure DeadEnd (gate : Gate) where
  depth : Nat
  introduced : Nat
  current : Nat
  ban : Nat
  refuted : dfsWith gate depth (introduced,current,ban) = false

def covered {gate : Gate} (entries : List (DeadEnd gate)) (depth : Nat) (state : State) : Bool :=
  entries.any fun entry =>
    entry.depth == depth && entry.introduced == state.1 && entry.current == state.2.1 &&
      (entry.ban &&& state.2.2) == entry.ban

theorem covered_sound {gate : Gate} (mono : AntitoneGate gate)
    (entries : List (DeadEnd gate)) (depth : Nat) (state : State) :
    covered entries depth state = true → dfsWith gate depth state = false := by
  obtain ⟨u,x,ban⟩ := state
  intro yes
  obtain ⟨entry,_,hit⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  obtain ⟨⟨⟨sameDepth,sameAxes⟩,sameVertex⟩,subset⟩ := hit
  apply Bool.eq_false_iff.mpr
  intro path
  have smaller := accept_subset mono depth u x entry.ban ban (submask_iff.mpr subset) path
  rw [← sameDepth,← sameAxes,← sameVertex,entry.refuted] at smaller
  exact Bool.noConfusion smaller

def cachedGate (gate : Gate) (entries : List (DeadEnd gate)) : Gate :=
  fun k state => gate k state && !covered entries (k+1) state

theorem cached_eq {gate : Gate} (mono : AntitoneGate gate) (entries : List (DeadEnd gate))
    (depth : Nat) (state : State) :
    dfsWith (cachedGate gate entries) depth state = dfsWith gate depth state := by
  induction depth generalizing state with
  | zero => rfl
  | succ k ih =>
    cases cut : covered entries (k+1) state
    · have same := funext ih
      simp [dfsWith,cachedGate,cut,same]
    · trans false
      · simp [dfsWith,cachedGate,cut]
      · exact (covered_sound mono entries (k+1) state cut).symm

theorem free_gate_antitone : AntitoneGate freeGate := by
  intro k u x a b sub kept
  have more : availableCount (b ||| SevenSnake.star x) ≤ availableCount (a ||| SevenSnake.star x) := by
    rw [availableCount_spec,availableCount_spec]
    apply Finset.sum_le_sum
    intro i _
    cases flag : (a ||| SevenSnake.star x).testBit i
    · cases (b ||| SevenSnake.star x).testBit i <;> decide
    · rw [sub.add _ i flag]
  exact decide_eq_true ((of_decide_eq_true kept : k ≤ availableCount (b ||| SevenSnake.star x)).trans more)

theorem checkedBatch_unchanged {beforeGate gate : Gate} (mono : AntitoneGate gate)
    (entries : List (DeadEnd gate)) (h d width index : Nat) :
    checkedBatch beforeGate (cachedGate gate entries) h d width index =
      checkedBatch beforeGate gate h d width index := by
  simp only [checkedBatch,cached_eq mono entries]

theorem h2_of_cached_batches {beforeGate gate : Gate}
    (safeBefore : GateSound beforeGate) (safeAfter : GateSound gate) (mono : AntitoneGate gate)
    (entries : List (DeadEnd gate)) (h d width batches : Nat)
    (depth : d+h = 51) (positive : 0 < width)
    (coverage : (gatedFringe beforeGate d h rootState).length ≤ width*batches)
    (checked : ∀ j < batches, checkedBatch beforeGate (cachedGate gate entries) h d width j = true) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1.H2 := by
  apply h2_of_checked_batches safeBefore safeAfter h d width batches depth positive coverage
  intro j lt
  simpa only [checkedBatch_unchanged mono entries] using checked j lt

#print axioms h2_of_cached_batches

end SevenSnakeReuse
