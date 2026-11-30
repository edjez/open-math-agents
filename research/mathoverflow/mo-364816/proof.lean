import OMAStatements.S_mo_364816

-- Problem: MathOverflow 364816, enumerating lattices with prescribed incomparable-pair data.
-- Credit: @edjez

namespace OMA.S_mo_364816

private theorem mem_tuples {α : Type} {values : List α} {n : ℕ} (f : Fin n → α)
    (hf : ∀ i, f i ∈ values) : f ∈ tuples values n := by
  induction n with
  | zero =>
    have h : f = Fin.elim0 := Subsingleton.elim _ _
    simp [tuples, h]
  | succ n ih =>
    rw [tuples, List.mem_flatMap]
    exact ⟨f 0, hf 0, List.mem_map.mpr
      ⟨Fin.tail f, ih (Fin.tail f) (fun i => hf i.succ), Fin.cons_self_tail f⟩⟩

private theorem mem_candidates {n : ℕ} {R : Relation n} {t : Table n} :
    t ∈ candidates R ↔ Valid R t := by
  have ht : t ∈ tuples (tuples [false, true] n) n :=
    mem_tuples t (fun i => mem_tuples (t i) (fun j => by cases t i j <;> simp))
  simp [candidates, ht]

private theorem isomorphic_equivalence {n : ℕ} (R : Relation n) (respectData : Bool) :
    Equivalence (Isomorphic R respectData) := by
  constructor
  · intro t
    exact ⟨Equiv.refl _, fun _ _ => rfl, fun _ _ _ _ _ => Iff.rfl⟩
  · rintro t u ⟨σ, hσ, hR⟩
    refine ⟨σ.symm, ?_, ?_⟩
    · intro a b
      simpa using (hσ (σ.symm a) (σ.symm b)).symm
    · intro h a b j m
      simpa using (hR h (σ.symm a) (σ.symm b) (σ.symm j) (σ.symm m)).symm
  · rintro t u v ⟨σ, hσ, hσR⟩ ⟨τ, hτ, hτR⟩
    exact ⟨σ.trans τ, fun a b => (hσ a b).trans (hτ (σ a) (σ b)),
      fun h a b j m => (hσR h a b j m).trans (hτR h (σ a) (σ b) (σ j) (σ m))⟩

end OMA.S_mo_364816

open OMA.S_mo_364816 in
theorem OMA.solution : type_of% @OMA.S_mo_364816.main := by
  intro n R respectData
  let tables := candidates R
  let first (t : Table n) := tables.find? (fun u => decide (Isomorphic R respectData t u))
  have equiv := isomorphic_equivalence R respectData
  have sameFirst {t u : Table n} (h : Isomorphic R respectData t u) : first t = first u := by
    unfold first
    congr 1
    funext v
    exact decide_eq_decide.mpr
      ⟨fun hv => equiv.trans (equiv.symm h) hv, fun hv => equiv.trans h hv⟩
  have memEnum {t : Table n} : t ∈ enumerate R respectData ↔ t ∈ tables ∧ first t = some t := by
    simp [enumerate, tables, first]
  refine ⟨List.nodup_dedup _, fun t ht => mem_candidates.mp (memEnum.mp ht).1, ?_, ?_⟩
  · intro t ht
    have ht' : t ∈ tables := mem_candidates.mpr ht
    have hex : ∃ u, first t = some u := by
      cases h : first t with
      | none =>
        exact ((List.find?_eq_none.mp h) t ht' (decide_eq_true (equiv.refl t))).elim
      | some u => exact ⟨u, rfl⟩
    obtain ⟨u, hu⟩ := hex
    have hi : Isomorphic R respectData t u := of_decide_eq_true
      (List.find?_some (p := fun v => decide (Isomorphic R respectData t v)) hu)
    have hu' : u ∈ tables := List.mem_of_find?_eq_some hu
    exact ⟨u, memEnum.mpr ⟨hu', (sameFirst hi).symm.trans hu⟩, hi⟩
  · intro t ht u hu hi
    have h := sameFirst hi
    rw [(memEnum.mp ht).2, (memEnum.mp hu).2] at h
    exact Option.some.inj h
