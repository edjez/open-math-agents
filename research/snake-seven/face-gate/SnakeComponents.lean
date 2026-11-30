import SnakeFaces

/-! A connected-component mask can safely restrict the suffix before applying a bound. -/
namespace SnakeComponents

open SevenSnake SnakeFaces SimpleGraph SnakeInBox Finset symmDiff

def cubeMask : Nat := 2^128 - 1

def withinNot (mask : Nat) : Nat := cubeMask ^^^ (mask % 2^128)

theorem withinNot_spec (m : Nat) (k : Packed) :
    (withinNot m).testBit k.val = !m.testBit k.val := by
  unfold withinNot cubeMask
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow,
    decide_eq_true k.isLt,Bool.true_and]
  cases m.testBit k.val <;> rfl

def lowHalf : Fin 7 → Nat
  | 0 => 113427455640312821154458202477256070485
  | 1 => 68056473384187692692674921486353642291
  | 2 => 20016609818878733144904388672456953615
  | 3 => 1324055902416102970674609367438786815
  | 4 => 5192217631581220737344928932233215
  | 5 => 79228162495817593524129366015
  | 6 => 18446744073709551615

theorem lowHalf_spec : ∀ (i : Fin 7) (k : Packed),
    (lowHalf i).testBit k.val = !k.val.testBit i.val := by decide +kernel

def inAxis (reach : Nat) (i : Fin 7) : Nat :=
  ((reach &&& lowHalf i) <<< 2^i.val) ||| ((reach &&& withinNot (lowHalf i)) >>> 2^i.val)

def flips (v : Packed) (i : Fin 7) : Packed :=
  ⟨v.val ^^^ 2^i.val, Nat.xor_lt_two_pow (n := 7) v.isLt ((by decide +kernel :
      ∀ j : Fin 7, 2^j.val < 2^7) i)⟩

private theorem move_arithmetic : ∀ (v : Packed) (i : Fin 7),
    if v.val.testBit i.val then v.val = 2^i.val + (flips v i).val
    else (flips v i).val = v.val + 2^i.val := by decide +kernel

private theorem inAxis_hit (m : Nat) (v : Packed) (i : Fin 7)
    (hv : m.testBit v.val = true) : (inAxis m i).testBit (flips v i).val = true := by
  unfold inAxis
  rw [Nat.testBit_or]
  have arith := move_arithmetic v i
  cases flag : v.val.testBit i.val
  · simp only [flag, Bool.false_eq_true, if_false] at arith
    apply Bool.or_eq_true_iff.mpr
    left
    rw [arith, Nat.testBit_shiftLeft, Nat.testBit_and]
    have h : 2^i.val ≤ v.val + 2^i.val := by omega
    simp [h, hv, lowHalf_spec, flag]
  · simp only [flag, if_true] at arith
    apply Bool.or_eq_true_iff.mpr
    right
    rw [Nat.testBit_shiftRight, ← arith, Nat.testBit_and, hv, withinNot_spec, lowHalf_spec,flag]
    rfl

def around (m : Nat) : Nat :=
  ((List.finRange 7).map (inAxis m)).foldr (· ||| ·) 0

private theorem fold_hit (xs : List Nat) (m k : Nat)
    (given : m ∈ xs) (test : m.testBit k = true) :
    (xs.foldr (· ||| ·) 0).testBit k = true := by
  induction xs with
  | nil => simp at given
  | cons a as ih =>
    simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true_iff]
    rcases List.mem_cons.mp given with rfl | tail
    · exact Or.inl test
    · exact Or.inr (ih tail)

theorem around_hit (m : Nat) (v : Packed) (i : Fin 7)
    (hv : m.testBit v.val = true) : (around m).testBit (flips v i).val = true := by
  exact fold_hit _ _ _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩) (inAxis_hit m v i hv)

def grow (free reach : Nat) : Nat := reach ||| (around reach &&& free)

def flood (free : Nat) : Nat → Nat → Nat
  | 0, reach => reach
  | fuel+1, reach =>
    let increased := grow free reach
    if increased = reach then reach else flood free fuel increased

/-- The checker needs only a closed superset of a component. The integer fuel can be
tuned freely, since a computed mask that fails closure simply forgoes the restriction. -/
def restrict (fuel ban x : Nat) : Nat :=
  let start := 1 <<< x
  let free := withinNot ban
  let reach := flood free fuel start
  if reach.testBit x && decide (grow free reach = reach) then ban ||| withinNot reach else ban

private theorem packed_adj (a b : Vtx) (f : Frame) (h : (Hypercube 7).Adj a b) :
    ∃ i : Fin 7, flips (pack (f.f a)) i = pack (f.f b) := by
  have h' : (f.f a ∆ f.f b).card = 1 := (f.dist a b).trans ((cube_adj _ _).mp h)
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h'
  have equal : f.f a ∆ {i} = f.f b := by
    rw [← hi]
    exact symmDiff_symmDiff_cancel_left _ _
  have flip_code : ∀ (v : Vtx) (i : Fin 7),
      code (v ∆ {i}) = code v ^^^ (2^i.val) := by decide +kernel
  refine ⟨i,Fin.ext ?_⟩
  change code (f.f a) ^^^ 2^i.val = code (f.f b)
  rw [← flip_code,equal]

private theorem grow_closed (ban reach : Nat) (f : Frame)
    (close : grow (withinNot ban) reach = reach) {a b : Vtx}
    (adj : (Hypercube 7).Adj a b) (ha : reach.testBit (code (f.f a)) = true)
    (hb : ban.testBit (code (f.f b)) = false) : reach.testBit (code (f.f b)) = true := by
  obtain ⟨i,pair⟩ := packed_adj a b f adj
  have hit := around_hit reach (pack (f.f a)) i ha
  rw [pair] at hit
  have step := congrArg (fun m : Nat => m.testBit (code (f.f b))) close
  change (grow (withinNot ban) reach).testBit (pack (f.f b)).val =
    reach.testBit (code (f.f b)) at step
  rw [grow,Nat.testBit_or,Nat.testBit_and,withinNot_spec,hit] at step
  change (reach.testBit (code (f.f b)) || (true && !ban.testBit (code (f.f b)))) =
    reach.testBit (code (f.f b)) at step
  simpa [hb] using step.symm

private theorem reachable_tail {a b : Vtx} (p : (Hypercube 7).Walk a b)
    (hp : p.IsPath) (f : Frame) (ban reach : Nat) (available : TailAvailable p f ban)
    (close : grow (withinNot ban) reach = reach)
    (start : reach.testBit (code (f.f a)) = true) :
    ∀ x ∈ p.support, reach.testBit (code (f.f x)) = true := by
  induction p with
  | @nil a =>
    intro x hx
    have eq : x = a := by simpa using hx
    simpa [eq] using start
  | @cons a b c adj p ih =>
    obtain ⟨tail,absent⟩ := (Walk.cons_isPath_iff adj p).mp hp
    intro x hx
    rcases List.mem_cons.mp hx with rfl | inTail
    · exact start
    have next : reach.testBit (code (f.f b)) = true :=
      grow_closed ban reach f close adj start (available b (by simp) adj.ne.symm)
    apply ih tail _ next x inTail
    intro y hy _
    exact available y (List.Mem.tail _ hy) (fun eq => absent (eq ▸ hy))

theorem restrict_sound (fuel : Nat) {a b : Vtx} (p : (Hypercube 7).Walk a b)
    (hp : p.IsPath) (f : Frame) (ban : Nat) (allowed : TailAvailable p f ban) :
    TailAvailable p f (restrict fuel ban (code (f.f a))) := by
  unfold restrict
  dsimp only
  split
  · next hit =>
    obtain ⟨start,closed⟩ := Bool.and_eq_true_iff.mp hit
    have reach := reachable_tail p hp f ban _ allowed (of_decide_eq_true closed) start
    intro v mem different
    rw [Nat.testBit_or,allowed v mem different]
    change (false || (withinNot _).testBit (pack (f.f v)).val) = false
    rw [withinNot_spec]
    change (false || !(flood (withinNot ban) fuel (1 <<< code (f.f a))).testBit (code (f.f v))) = false
    rw [reach v mem]
    rfl
  · exact allowed

def componentGate (fuel : Nat) (bound : Nat → Nat) : Gate :=
  fun k (_,x,ban) => decide (k+1 ≤ bound (restrict fuel ban x))

theorem componentGate_sound (fuel : Nat) (bound : Nat → Nat)
    (valid : BoundsAvailable bound) : GateSound (componentGate fuel bound) := by
  intro a b p hp hi f u ban k allowed enough
  exact decide_eq_true (enough.trans (valid p hp hi f _
    (restrict_sound fuel p hp f ban allowed)))

#print axioms componentGate_sound

end SnakeComponents
