import Erdos64GluingWindows

/-! The allowable small-cell transit profiles, and their short-cycle restrictions. -/
namespace Erdos64SmallCells

open SimpleGraph Finset Erdos64GluingWindows

abbrev Profile := Fin 6

abbrev low : Profile → ℕ := ![1,2,3,4,4,6]
abbrev high : Profile → ℕ := ![1,3,7,7,15,15]

def squareException (profiles : List Profile) : Prop :=
  (profiles.count 0 = 3 ∧ profiles.count 1 = 1) ∨
    (profiles.count 0 = 1 ∧ profiles.count 1 = 2 ∧ profiles.count 3 = 1)

instance (l : List Profile) : Decidable (squareException l) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

theorem square_table :
    ∀ a b c d : Profile,
      (∃ k : Fin 4, low a+low b+low c+low d ≤ 2^(k.val+2) ∧
        2^(k.val+2) ≤ high a+high b+high c+high d) ∨ squareException [a,b,c,d] := by
  decide +kernel

theorem bigon_table :
    ∀ a b : Profile, a ≠ 0 ∨ b ≠ 0 →
      ∃ k : Fin 4, low a+low b ≤ 2^(k.val+2) ∧ 2^(k.val+2) ≤ high a+high b := by
  decide +kernel

private theorem window_from_square (ts : List Profile) (len : ts.length = 4)
    (ordinary : ¬ squareException ts) :
    ∃ k : Fin 4, (ts.map low).sum ≤ 2^(k.val+2) ∧ 2^(k.val+2) ≤ (ts.map high).sum := by
  obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, ts = [a,b,c,d] := by
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e,es⟩⟩⟩⟩⟩ <;> simp_all
  simpa [Nat.add_assoc] using (square_table a b c d).resolve_right ordinary

private theorem cost_of_list {I : Type*} [DecidableEq I] (s : List I) (nd : s.Nodup)
    (f : I → ℕ) : ∑ i ∈ s.toFinset, f i = (s.map f).sum := by
  induction s with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨no,b⟩ := List.nodup_cons.mp nd
    have skip : v ∉ vs.toFinset := by simpa using no
    simp [Finset.sum_insert skip,ih b]

/-- A square in a small-cell contraction forces a dyadic cycle unless its transit
profiles have one of the two exceptional multisets. -/
theorem lift_square {V I : Type*} [DecidableEq I] {G : SimpleGraph V}
    (w : I → Window G) (profile : I → Profile)
    (correct : ∀ i, (w i).lo = low (profile i) ∧ (w i).hi = high (profile i))
    (indices : List I) (length : indices.length = 4) (distinct : indices.Nodup)
    (nonempty : indices ≠ [])
    (disjoint : ∀ {i j}, i ≠ j → Disjoint (w i).inside (w j).inside)
    (next : indices.IsChain (fun i j => G.Adj (w i).exit (w j).entry))
    (closing : G.Adj (w (indices.getLast nonempty)).exit (w (indices.head nonempty)).entry)
    (ordinary : ¬ squareException (indices.map profile)) :
    ∃ k : Fin 4, cycleGraph (2^(k.val+2)) ⊑ G := by
  obtain ⟨k,lo,hi⟩ := window_from_square (indices.map profile) (by simpa using length) ordinary
  refine ⟨k,lift w indices distinct nonempty disjoint next closing ?_ ?_ ?_⟩
  · have := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ k.val+2 by omega)
    exact (by decide : 3 ≤ 2^2).trans this
  · rw [cost_of_list indices distinct]
    simpa only [List.map_map,Function.comp_def,← funext (fun i => (correct i).1)] using lo
  · rw [cost_of_list indices distinct]
    simpa only [List.map_map,Function.comp_def,← funext (fun i => (correct i).2)] using hi

/-- Two contracted parallel edges with a nonsingleton endpoint force a dyadic cycle. -/
theorem lift_bigon {V I : Type*} [DecidableEq I] {G : SimpleGraph V}
    (w : I → Window G) (a b : I)
    (disjoint : Disjoint (w a).inside (w b).inside)
    (forward : G.Adj (w a).exit (w b).entry) (back : G.Adj (w b).exit (w a).entry)
    (pa pb : Profile) (nontrivial : pa ≠ 0 ∨ pb ≠ 0)
    (alo : (w a).lo = low pa) (ahi : (w a).hi = high pa)
    (blo : (w b).lo = low pb) (bhi : (w b).hi = high pb) :
    ∃ k : Fin 4, cycleGraph (2^(k.val+2)) ⊑ G := by
  obtain ⟨k,lo,hi⟩ := bigon_table pa pb nontrivial
  let i : Bool → I := fun v => if v then a else b
  let ww : Bool → Window G := w ∘ i
  have hdis : ∀ {c d}, c ≠ d → Disjoint (ww c).inside (ww d).inside := by
    intro c d h
    cases c <;> cases d <;> simp_all [ww,i,disjoint_comm]
  have nd' : [true,false].Nodup := by simp
  refine ⟨k,lift ww [true,false] nd' (by simp) hdis
    (by simpa [ww,i] using forward) (by simpa [ww,i] using back) ?_ ?_ ?_⟩
  · have := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ k.val+2 by omega)
    exact (by decide : 3 ≤ 2^2).trans this
  · simpa [cost_of_list _ nd',ww,i,alo,blo] using lo
  · simpa [cost_of_list _ nd',ww,i,ahi,bhi] using hi

/-- Profiles for the three unordered port pairs, in an arbitrary chosen
orientation. The asymmetric order-seven and order-fifteen cells may put
their special pair in any of the three positions. -/
def kindProfiles (kind : Fin 5) (special : Fin 3) (pair : Fin 3) : Profile :=
  match kind.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => if pair = special then 3 else 2
  | _ => if pair = special then 5 else 4

abbrev kindSlack : Fin 5 → ℤ := ![-3,-3,3,1,17]

def slack (profile : Profile) : ℤ := (high profile : ℤ) - 2 * (low profile : ℤ)

theorem sum_slack :
    ∀ kind : Fin 5, ∀ special : Fin 3,
      (∑ pair : Fin 3, slack (kindProfiles kind special pair)) = kindSlack kind := by
  decide +kernel

end Erdos64SmallCells
