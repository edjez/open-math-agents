import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1
import Mathlib

/-! Decode induced paths by introducing new axes in order of first use. A coordinate
permutation fixing the previously used axes leaves the whole path history unchanged.
The first-use-axis normalization and frontier method adapt the six-dimensional proof
by @marcusbuffett (#3682) and @AuraFamerCode (#31840), including the induced-path tail
and endpoint arguments adapted from @dk8827. -/
namespace SevenSnake
open SimpleGraph Finset symmDiff SnakeInBox

variable {V : Type} {G : SimpleGraph V}

private theorem no_neighbors_of_not_mem {a b x : V} (p : G.Walk a b)
    (hx : x ∉ p.support) : p.toSubgraph.neighborSet x = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact hx (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hy))

theorem start_neighbors {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    p.toSubgraph.neighborSet a = if p.Nil then ∅ else {p.snd} := by
  cases p with
  | nil => simp [neighborSet_singletonSubgraph]
  | cons h p =>
    rw [Walk.cons_isPath_iff] at hp
    simp [Subgraph.neighborSet_sup, no_neighbors_of_not_mem p hp.2]

theorem tail_induced {a b c : V} (h : G.Adj a b) (p : G.Walk b c)
    (hp : (Walk.cons h p).IsPath) (hi : (Walk.cons h p).toSubgraph.IsInduced) :
    p.toSubgraph.IsInduced := by
  have ha := ((Walk.cons_isPath_iff h p).mp hp).2
  intro x hx y hy hxy
  have hfull : (Walk.cons h p).toSubgraph.Adj x y :=
    hi ((Walk.cons h p).mem_verts_toSubgraph.mpr (by simp [p.mem_verts_toSubgraph.mp hx]))
      ((Walk.cons h p).mem_verts_toSubgraph.mpr (by simp [p.mem_verts_toSubgraph.mp hy])) hxy
  rw [Walk.toSubgraph, Subgraph.sup_adj] at hfull
  refine hfull.resolve_left ?_
  have hxa : x ≠ a := fun e => ha (e ▸ p.mem_verts_toSubgraph.mp hx)
  have hya : y ≠ a := fun e => ha (e ▸ p.mem_verts_toSubgraph.mp hy)
  simp [subgraphOfAdj_adj, Sym2.eq, hxa.symm, hya.symm]

theorem cube_adj {n : ℕ} (a b : Finset (Fin n)) :
    (SnakeInBox.Hypercube n).Adj a b ↔ (a ∆ b).card = 1 := by
  rw [SnakeInBox.Hypercube, SimpleGraph.fromRel_adj, symmDiff_comm b a, or_self]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp at h


abbrev Vtx := Finset (Fin 7)
def code (v : Vtx) : ℕ := ∑ i ∈ v, 2^i.val
def star (x : ℕ) : ℕ := (1 <<< x) ||| (1 <<< (x ^^^ 1)) ||| (1 <<< (x ^^^ 2)) |||
  (1 <<< (x ^^^ 4)) ||| (1 <<< (x ^^^ 8)) ||| (1 <<< (x ^^^ 16)) ||| (1 <<< (x ^^^ 32)) ||| (1 <<< (x ^^^ 64))
private theorem flipCode : ∀ (v : Vtx) (i : Fin 7),
    code (v ∆ {i}) = code v ^^^ (2^i.val) := by decide +kernel

theorem codeInj : Function.Injective code := by
  have decode : ∀ x : Vtx, Finset.univ.filter (fun i : Fin 7 => (code x).testBit i.val) = x := by
    decide +kernel
  intro x y h
  rw [← decode x, ← decode y, h]

private theorem starSpec (x y : ℕ) : (star x).testBit y = true ↔
    x = y ∨ ∃ i : Fin 7, x ^^^ 2^i.val = y := by
  simp [star,Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow,Fin.exists_fin_succ,or_assoc]

theorem blocks (x y : Vtx) : (star (code x)).testBit (code y) = true ↔
    x = y ∨ (x ∆ y).card = 1 := by
  rw [starSpec]
  constructor
  · rintro (he | ⟨i,hi⟩)
    · exact Or.inl (codeInj he)
    · rw [← flipCode] at hi
      rw [← codeInj hi, symmDiff_symmDiff_cancel_left]
      simp
  · rintro (rfl | h)
    · exact Or.inl rfl
    · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
      refine Or.inr ⟨i,?_⟩
      rw [← flipCode,← hi,symmDiff_symmDiff_cancel_left]

def Small (u : ℕ) (v : Vtx) := ∀ i ∈ v, i.val < u

structure Frame where
  f : Vtx ↪ Vtx
  dist : ∀ x y, (f x ∆ f y).card = (x ∆ y).card

private theorem mapDiff (e : Equiv.Perm (Fin 7)) (x y : Vtx) :
    (x ∆ y).map e.toEmbedding = x.map e.toEmbedding ∆ y.map e.toEmbedding := by
  simp only [Finset.symmDiff_def, Finset.map_union, Finset.map_sdiff]

private def changeFrame (e : Equiv.Perm (Fin 7)) (f : Frame) : Frame where
  f := f.f.trans ⟨Finset.map e.toEmbedding, Finset.map_injective _⟩
  dist x y := by
    change ((f.f x).map _ ∆ (f.f y).map _).card = _
    rw [← mapDiff, Finset.card_map, f.dist]

private theorem normalize (f : Frame) {u : ℕ} {a b : Vtx} (h : (Hypercube 7).Adj a b) :
    ∃ (g : Frame) (i : Fin 7), i.val ≤ u ∧
    (∀ z, Small u (f.f z) → g.f z = f.f z) ∧ g.f b = g.f a ∆ {i} := by
  obtain ⟨j,hj⟩ := card_eq_one.mp ((f.dist a b).trans ((cube_adj _ _).mp h))
  have hb : f.f b = f.f a ∆ {j} := by rw [← hj, symmDiff_symmDiff_cancel_left]
  by_cases hjlt : j.val ≤ u
  · exact ⟨f,j,hjlt,fun _ _ => rfl,hb⟩
  let i : Fin 7 := ⟨u, by omega⟩
  let e := Equiv.swap j i
  refine ⟨changeFrame e f,i,le_rfl,?_,?_⟩
  · intro z hz
    change (f.f z).map e.toEmbedding = f.f z
    apply Finset.ext
    intro c
    have fixed (t : Fin 7) (ht : t ∈ f.f z) : e t = t := by
      have := hz t ht
      exact Equiv.swap_apply_of_ne_of_ne (by intro eq; subst t; omega)
        (by intro eq; subst t; change u < u at this; omega)
    constructor
    · intro ht
      obtain ⟨t,ht,he⟩ := Finset.mem_map.mp ht
      change e t = c at he
      rwa [← he, fixed t ht]
    · intro ht
      exact Finset.mem_map.mpr ⟨c,ht,fixed c ht⟩
  · change (f.f b).map e.toEmbedding = (f.f a).map e.toEmbedding ∆ {i}
    rw [hb,mapDiff,Finset.map_singleton]
    simp [e]

def history (f : Frame) : List Vtx → ℕ
  | [] => 0
  | h :: hs => history f hs ||| star (code (f.f h))

private theorem history_congr (f g : Frame) (hs : List Vtx)
    (he : ∀ z ∈ hs, f.f z = g.f z) : history f hs = history g hs := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [history, ih (fun z hz => he z (by simp [hz])), he h (by simp)]

private theorem clear (f : Frame) {hs : List Vtx} {x : Vtx}
    (hc : ∀ z ∈ hs, z ≠ x ∧ ¬ (Hypercube 7).Adj z x) :
    (history f hs).testBit (code (f.f x)) = false := by
  induction hs with
  | nil => simp [history]
  | cons z hs ih =>
    rw [history,Nat.testBit_or,ih (fun y hy => hc y (by simp [hy])),Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro ht
    rcases (blocks _ _).mp ht with he | ha
    · exact (hc z (by simp)).1 (f.f.injective he)
    · rw [f.dist] at ha
      exact (hc z (by simp)).2 ((cube_adj _ _).mpr ha)

-- Number of introduced coordinate axes, current vertex, and closed neighborhoods of past vertices.
abbrev State := ℕ × ℕ × ℕ
def next (s : State) : List State :=
  let (u,x,ban) := s
  (List.range (min 7 (u+1))).filterMap fun i =>
    let y := x ^^^ (2^i)
    if ban.testBit y then none else some (max u (i+1), y, ban ||| star x)
private def freeByte (b : ℕ) : ℕ := (0x112122312232334122323342334344512232334233434452334344534454556122323342334344523343445344545562334344534454556344545564556566712232334233434452334344534454556233434453445455634454556455656672334344534454556344545564556566734454556455656674556566756676778 >>> (4*(b%256)))%16
private def freeBytes : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1,b => freeByte b + freeBytes k (b >>> 8)

private theorem byteCount (b : ℕ) :
    freeByte b = ∑ i ∈ Finset.range 8, if b.testBit i then 0 else 1 := by
  have tab : ∀ v : Fin 256, freeByte v.val = ∑ i ∈ Finset.range 8,
      if v.val.testBit i then 0 else 1 := by decide +kernel
  let v : Fin 256 := ⟨b%256,Nat.mod_lt _ (by decide)⟩
  calc
    freeByte b = freeByte v.val := by simp [freeByte,v]
    _ = _ := (tab v).trans (Finset.sum_congr rfl (by
      intro i hi
      change (if (b % 2^8).testBit i then _ else _) = _
      rw [Nat.testBit_mod_two_pow b 8 i]; simp [Finset.mem_range.mp hi]))

private theorem freeCount (k b : ℕ) : freeBytes k b =
    ∑ i ∈ Finset.range (8*k), if b.testBit i then 0 else 1 := by
  induction k generalizing b with
  | zero => simp [freeBytes]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (8*k), Finset.sum_range_add, freeBytes, byteCount, ih]
    simp only [Nat.testBit_shiftRight]

theorem fitsMask {a b : Vtx} (p : (Hypercube 7).Walk a b) (hp : p.IsPath)
    (f : Frame) (ban : ℕ)
    (hc : ∀ x ∈ p.support, x ≠ a → ban.testBit (code (f.f x)) = false) :
    p.length ≤ freeBytes 16 ban := by
  have limit : ∀ x : Vtx, code x < 128 := by decide +kernel
  let E := p.support.toFinset.erase a
  have hcard : E.card = p.length := by
    simp [E,Finset.card_erase_of_mem, List.toFinset_card_of_nodup hp.support_nodup]
  let A := (Finset.range 128).filter (fun i => ban.testBit i = false)
  have sub : E.image (fun v => code (f.f v)) ⊆ A := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (limit _), hc v (List.mem_toFinset.mp hm) hne⟩
  have hh := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (fun _ _ he => f.f.injective (codeInj he)),hcard] at hh
  convert hh using 1
  rw [freeCount]
  simp only [A, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases ban.testBit i <;> decide

/-- All non-initial vertices of the suffix must be available in the encoded mask. -/
def TailAvailable {a b : Vtx} (p : (Hypercube 7).Walk a b) (f : Frame) (ban : ℕ) : Prop :=
  ∀ v ∈ p.support, v ≠ a → ban.testBit (code (f.f v)) = false

/-- A certified upper bound for the length of any induced suffix with this available mask. -/
def BoundsAvailable (bound : ℕ → ℕ) : Prop :=
  ∀ {a b : Vtx} (p : (Hypercube 7).Walk a b), p.IsPath → p.toSubgraph.IsInduced →
    ∀ (f : Frame) (ban : ℕ), TailAvailable p f ban → p.length ≤ bound ban

abbrev Gate := ℕ → State → Bool

/-- A gate is tested when one move remains before the stated depth. -/
def GateSound (keep : Gate) : Prop :=
  ∀ {a b : Vtx} (p : (Hypercube 7).Walk a b), p.IsPath → p.toSubgraph.IsInduced →
    ∀ (f : Frame) (u ban k : ℕ), TailAvailable p f ban → k+1 ≤ p.length →
      keep k (u,code (f.f a),ban) = true

def dfsWith (keep : Gate) : ℕ → State → Bool
  | 0, _ => true
  | k+1, s => keep k s && (next s).any (dfsWith keep k)

def boundGate (bound : ℕ → ℕ) : Gate := fun k (_,x,ban) =>
  decide (k ≤ bound (ban ||| star x))

theorem boundGate_sound {bound : ℕ → ℕ} (valid : BoundsAvailable bound) :
    GateSound (boundGate bound) := by
  intro a c p hp hi f u ban k allowed enough
  cases p with
  | nil => simp at enough
  | @cons a b c h p =>
    obtain ⟨tailPath, absent⟩ := (Walk.cons_isPath_iff h p).mp hp
    apply decide_eq_true
    refine (show k ≤ p.length by simpa using enough).trans
      (valid p tailPath (tail_induced h p hp hi) f _ ?_)
    intro x hx ne
    have different : x ≠ a := fun eq => absent (eq ▸ hx)
    have notAdj : ¬ (Hypercube 7).Adj a x := by
      intro ax
      have hf := hi (Walk.start_mem_verts_toSubgraph (Walk.cons h p))
        ((Walk.cons h p).mem_verts_toSubgraph.mpr (by simp [hx])) ax
      change x ∈ (Walk.cons h p).toSubgraph.neighborSet a at hf
      rw [start_neighbors _ hp] at hf
      exact ne (by simpa using hf)
    rw [Nat.testBit_or,allowed x (by simp [hx]) different,Bool.false_or]
    apply Bool.eq_false_iff.mpr
    rintro yes
    rcases (blocks _ _).mp yes with same | edge
    · exact different ((f.f.injective same).symm)
    · apply notAdj
      exact (cube_adj _ _).mpr ((f.dist a x).symm ▸ edge)

def freeGate : Gate := boundGate (freeBytes 16)

theorem freeGate_sound : GateSound freeGate :=
  boundGate_sound (fun p hp _ f ban avail => fitsMask p hp f ban avail)

theorem complete {keep : Gate} (keepSound : GateSound keep) {k : ℕ} {a b : Vtx} (p : (Hypercube 7).Walk a b)
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) (hk : k ≤ p.length)
    (f : Frame) (u : ℕ) (hs : List Vtx) (hu : ∀ z ∈ a::hs, Small u (f.f z))
    (hc : ∀ x ∈ p.support, x ≠ a → ∀ z ∈ hs, z ≠ x ∧ ¬ (Hypercube 7).Adj z x) :
    dfsWith keep k (u, code (f.f a), history f hs) = true := by
  induction k generalizing a b f u hs with
  | zero => rfl
  | succ k ih =>
    cases p with
    | nil => simp at hk
    | @cons a b c h p =>
      obtain ⟨hpath, ha⟩ := (Walk.cons_isPath_iff h p).mp hp
      obtain ⟨g,i,hidx,hfix,hflip⟩ := normalize f (u := u) h
      have he (z) (hz : z ∈ a::hs) := hfix z (hu z hz)
      have hstart := he a (by simp)
      have hhist := history_congr g f hs (fun z hz => he z (by simp [hz]))
      have hcode : code (g.f b) = code (f.f a) ^^^ 2^i.val := by rw [hflip, flipCode,hstart]
      have safe := clear g (hc b (by simp) h.ne.symm)
      have htail : ∀ x ∈ p.support, x ≠ b → ∀ z ∈ a::hs, z ≠ x ∧ ¬(Hypercube 7).Adj z x := by
        intro x hx hxb z hz
        have hxa : x ≠ a := fun e => ha (e ▸ hx)
        rcases List.mem_cons.mp hz with hz | hz
        · subst z
          refine ⟨hxa.symm,?_⟩
          intro hax
          have hf := hi (Walk.start_mem_verts_toSubgraph (Walk.cons h p))
            ((Walk.cons h p).mem_verts_toSubgraph.mpr (by simp [hx])) hax
          change x ∈ (Walk.cons h p).toSubgraph.neighborSet a at hf
          rw [start_neighbors _ hp] at hf
          exact hxb (by simpa using hf)
        · exact hc x (by simp [hx]) hxa z hz
      apply Bool.and_eq_true_iff.mpr
      refine ⟨keepSound (Walk.cons h p) hp hi f u (history f hs) k ?_ hk, ?_⟩
      · intro x hx ne
        exact clear f (hc x hx ne)
      apply List.any_eq_true.mpr
      refine ⟨(max u (i.val+1), code (g.f b), history g (a::hs)),?_,?_⟩
      · apply List.mem_filterMap.mpr
        refine ⟨i.val, List.mem_range.mpr (lt_min i.isLt (by omega)),?_⟩
        simp only [←hcode, ←hhist, safe, Bool.false_eq_true, if_false, history, hstart]
      apply ih p hpath (tail_induced h p hp hi) (by simpa using hk)
      · intro z hz t ht
        rcases List.mem_cons.mp hz with hz | hz
        · subst z
          rw [hflip] at ht
          rcases Finset.mem_union.mp (Finset.symmDiff_subset_union ht) with ht | ht
          · rw [hstart] at ht
            exact (hu a (by simp) t ht).trans_le (le_max_left ..)
          · have := Finset.mem_singleton.mp ht
            subst t
            exact (Nat.lt_succ_self _).trans_le (le_max_right ..)
        · rw [he z hz] at ht
          exact (hu z hz t ht).trans_le (le_max_left ..)
      · exact htail

def fringe : ℕ → State → List State
  | 0, s => [s]
  | h+1, s => (next s).flatMap (fringe h)

theorem cut (keep : Gate) (h d : ℕ) (s : State) (hp : dfsWith keep (d+h) s = true) :
    ∃ t ∈ fringe h s, dfsWith keep d t = true := by
  induction h generalizing s with
  | zero => exact ⟨s,by simp [fringe],hp⟩
  | succ h ih =>
    obtain ⟨v,hv,hh⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hp).2
    obtain ⟨t,ht,hd⟩ := ih v hh
    exact ⟨t,List.mem_flatMap.mpr ⟨v,hv,ht⟩,hd⟩

def rootState : State := (0,0,0)

theorem h2_of_closed {keep : Gate} (safe : GateSound keep)
    (closed : dfsWith keep 51 rootState = false) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1.H2 := by
  apply csSup_le'
  rintro k ⟨S,hi,a,b,p,hp,rfl,rfl⟩
  by_contra! h
  let f : Frame := ⟨⟨fun x => x ∆ a, fun _ _ => symmDiff_left_inj.mp⟩,fun x y => by
    change ((x ∆ a) ∆ (y ∆ a)).card = _
    rw [← symmDiff_assoc, symmDiff_right_comm x a y, symmDiff_symmDiff_cancel_right]⟩
  have hf := complete safe p hp hi (show 51 ≤ p.length by omega) f 0 [] (by
    intro z hz
    have he : z = a := by simpa using hz
    subst z
    change Small 0 (a ∆ a)
    simp [Small]) (by simp)
  change dfsWith keep 51 (0,code (a ∆ a),0) = true at hf
  have yes : dfsWith keep 51 rootState = true := by simpa [code,rootState] using hf
  rw [closed] at yes
  cases yes

theorem h2_of_frontier {keep : Gate} (safe : GateSound keep) (h d : ℕ)
    (depth : d+h = 51)
    (checked : ∀ terminal ∈ fringe h rootState, dfsWith keep d terminal = false) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1.H2 := by
  apply h2_of_closed safe
  apply Bool.eq_false_iff.mpr
  intro yes
  rw [← depth] at yes
  obtain ⟨t,mem,done⟩ := cut keep h d rootState yes
  simp [checked t mem] at done

/-- Enumerate the native preorder frontier, applying only the prefix gate
before the frontier is reached. A frontier state is listed before its own test. -/
def gatedFringe (beforeGate : Gate) (tail : ℕ) : ℕ → State → List State
  | 0, s => [s]
  | h+1, s => if beforeGate (tail+h) s then
      (next s).flatMap (gatedFringe beforeGate tail h) else []

def mixedGate (cutoff : ℕ) (beforeGate suffix : Gate) : Gate :=
  fun k s => if cutoff ≤ k then beforeGate k s else suffix k s

theorem mixedGate_sound {beforeGate suffix : Gate}
    (left : GateSound beforeGate) (right : GateSound suffix) (cutoff : ℕ) :
    GateSound (mixedGate cutoff beforeGate suffix) := by
  intro a b p hp induced f u ban k available enough
  unfold mixedGate
  split
  · exact left p hp induced f u ban k available enough
  · exact right p hp induced f u ban k available enough

private theorem suffix_eq (beforeGate suffix : Gate) (d k : ℕ) (le : k ≤ d) (s : State) :
    dfsWith (mixedGate d beforeGate suffix) k s = dfsWith suffix k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [dfsWith, mixedGate, if_neg (show ¬ d ≤ k by omega)]
    congr 1
    exact List.any_congr rfl (fun t => ih (by omega) t)

theorem gated_cut (beforeGate suffix : Gate) (h d : ℕ) (s : State)
    (yes : dfsWith (mixedGate d beforeGate suffix) (d+h) s = true) :
    ∃ t ∈ gatedFringe beforeGate d h s, dfsWith suffix d t = true := by
  induction h generalizing s with
  | zero =>
    refine ⟨s,by simp [gatedFringe],?_⟩
    rw [← suffix_eq beforeGate suffix d d le_rfl s]
    exact yes
  | succ h ih =>
    have accepted : beforeGate (d+h) s = true :=
      by simpa [dfsWith, mixedGate] using (Bool.and_eq_true_iff.mp yes).1
    obtain ⟨v,hv,hh⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp yes).2
    obtain ⟨t,ht,closed⟩ := ih v hh
    exact ⟨t, by simp only [gatedFringe, accepted, if_true]
                 exact List.mem_flatMap.mpr ⟨v,hv,ht⟩, closed⟩

theorem h2_of_gated_frontier {beforeGate suffix : Gate} (left : GateSound beforeGate)
    (right : GateSound suffix) (h d : ℕ) (depth : d+h = 51)
    (checked : ∀ t ∈ gatedFringe beforeGate d h rootState, dfsWith suffix d t = false) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1.H2 := by
  apply h2_of_closed (mixedGate_sound left right d)
  apply Bool.eq_false_iff.mpr
  intro yes
  rw [← depth] at yes
  obtain ⟨t,mem,done⟩ := gated_cut beforeGate suffix h d rootState yes
  simp [checked t mem] at done

def availableCount : Nat → Nat := freeBytes 16

theorem availableCount_spec (mask : Nat) : availableCount mask =
    ∑ i ∈ Finset.range 128, if mask.testBit i then 0 else 1 := freeCount 16 mask

theorem availableCount_sound : BoundsAvailable availableCount :=
  fun p hp _ f ban available => fitsMask p hp f ban available

end SevenSnake
