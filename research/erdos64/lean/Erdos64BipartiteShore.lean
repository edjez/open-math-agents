import Mathlib

namespace Erdos64BipartiteShore

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Counts oriented incidences from one set to another. For disjoint sets each
crossing edge is counted once. -/
noncomputable def incidences (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0

omit [Fintype V] in
theorem incidences_comm (G : SimpleGraph V) (A B : Finset V) :
    incidences G A B = incidences G B A := by
  unfold incidences
  rw [sum_comm]
  simp only [G.adj_comm]

omit [Fintype V] in
private theorem incidences_union_right (G : SimpleGraph V) (A B C : Finset V)
    (h : Disjoint B C) :
    incidences G A (B ∪ C) = incidences G A B + incidences G A C := by
  simp only [incidences, sum_union h, sum_add_distrib]

omit [Fintype V] in
private theorem incidences_union_left (G : SimpleGraph V) (A B C : Finset V)
    (h : Disjoint A B) :
    incidences G (A ∪ B) C = incidences G A C + incidences G B C := by
  rw [incidences_comm G _ C, incidences_union_right G C A B h,
    incidences_comm G C A, incidences_comm G C B]

private theorem incidences_univ (G : SimpleGraph V) (A : Finset V)
    (cubic : ∀ v, G.degree v = 3) : incidences G A univ = 3 * A.card := by
  unfold incidences
  calc
    _ = ∑ _a ∈ A, (3 : ℕ) := by
      apply sum_congr rfl
      intro a _
      have h : (univ.filter (G.Adj a)) = G.neighborFinset a := by
        ext b
        simp
      rw [sum_boole, h, Nat.cast_id, G.card_neighborFinset_eq_degree, cubic]
    _ = _ := by simp [mul_comm]

omit [Fintype V] in
private theorem incidences_self_eq_zero_iff (G : SimpleGraph V) (A : Finset V) :
    incidences G A A = 0 ↔ G.IsIndepSet (A : Set V) := by
  rw [incidences, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    isIndepSet_iff]
  constructor
  · intro h a ha b hb _ hab
    have hn := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (h a ha) b hb
    simp [hab] at hn
  · intro h a ha
    apply sum_eq_zero
    intro b hb
    by_cases hab : G.Adj a b
    · exact (h ha hb hab.ne hab).elim
    · simp [hab]

/-- An independent set in a nonbipartite cubic graph occupies strictly less
than half of the vertices. Equality would make the complement independent. -/
theorem indep_lt_half (G : SimpleGraph V) (cubic : ∀ v, G.degree v = 3)
    (nonbip : ¬G.IsBipartite) {A : Finset V} (hA : G.IsIndepSet (A : Set V)) :
    2 * A.card < Fintype.card V := by
  have hsplit (B : Finset V) :
      3 * B.card = incidences G B A + incidences G B Aᶜ := by
    rw [← incidences_union_right G B A Aᶜ disjoint_compl_right, union_compl,
      incidences_univ G B cubic]
  have hleft := hsplit A
  have hright := hsplit Aᶜ
  rw [(incidences_self_eq_zero_iff G A).mpr hA, zero_add,
    ← incidences_comm G Aᶜ A] at hleft
  have hcard : Aᶜ.card + A.card = Fintype.card V := by
    rw [Finset.card_compl]
    exact Nat.sub_add_cancel (Finset.card_le_univ A)
  by_contra! h
  have hzero : incidences G Aᶜ Aᶜ = 0 := by omega
  have hAc := (incidences_self_eq_zero_iff G Aᶜ).mp hzero
  apply nonbip
  apply isBipartite_iff_exists_isBipartiteWith.mpr
  refine ⟨(A : Set V), (Aᶜ : Finset V), ?_, ?_⟩
  · exact Finset.disjoint_coe.mpr disjoint_compl_right
  · intro a b hab
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
    · exact (hA ha hb hab.ne hab).elim
    · exact Or.inl ⟨ha, mem_compl.mpr hb⟩
    · exact Or.inr ⟨mem_compl.mpr ha, hb⟩
    · exact (hAc (mem_compl.mpr ha) (mem_compl.mpr hb) hab.ne hab).elim

private theorem neighbor_count_le (G : SimpleGraph V) {A B C : Finset V}
    (cover : ∀ a ∈ A, ∀ b, G.Adj a b → b ∈ B ∪ C) :
    (A.biUnion (fun v => G.neighborFinset v)).card ≤ B.card + incidences G A C := by
  let out (a : V) := C.filter (G.Adj a)
  have hsub : A.biUnion (fun v => G.neighborFinset v) ⊆ B ∪ A.biUnion out := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := mem_biUnion.mp hb
    have adj := (G.mem_neighborFinset a b).mp hab
    rcases mem_union.mp (cover a ha b adj) with hb | hb
    · exact mem_union_left _ hb
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨hb, adj⟩⟩)
  calc
    _ ≤ (B ∪ A.biUnion out).card := card_le_card hsub
    _ ≤ B.card + (A.biUnion out).card := card_union_le _ _
    _ ≤ B.card + ∑ a ∈ A, (out a).card := Nat.add_le_add_left card_biUnion_le _
    _ = _ := by simp [incidences, out]

/-- In the cubic nonbipartite expansion case of Erdős 64, a bipartite induced
shore with at least two vertices in its larger color class has at least five
outgoing edges. A shore on at least four vertices has at least six.
A five-edge shore has three vertices, split two to one between the colors.
A six-edge shore on at least five vertices is balanced, with three edges
leaving each color. -/
theorem bipartite_shore_cut (G : SimpleGraph V) (cubic : ∀ v, G.degree v = 3)
    (nonbip : ¬G.IsBipartite)
    (expand : ∀ S : Finset V, G.IsIndepSet (S : Set V) → 2 ≤ S.card →
      2 * S.card < Fintype.card V → S.card + 3 ≤ (S.biUnion (fun v => G.neighborFinset v)).card)
    {A B : Finset V} (disjoint : Disjoint A B)
    (indA : G.IsIndepSet (A : Set V)) (indB : G.IsIndepSet (B : Set V))
    (large : 2 ≤ A.card) (_ordered : B.card ≤ A.card) :
    let cut := incidences G (A ∪ B) (A ∪ B)ᶜ
    5 ≤ cut ∧ (4 ≤ A.card + B.card → 6 ≤ cut) ∧
      (cut = 5 → A.card = 2 ∧ B.card = 1 ∧
        incidences G A (A ∪ B)ᶜ = 4 ∧ incidences G B (A ∪ B)ᶜ = 1) ∧
      (5 ≤ A.card + B.card → cut = 6 →
        A.card = B.card ∧ incidences G A (A ∪ B)ᶜ = 3 ∧ incidences G B (A ∪ B)ᶜ = 3) := by
  let C := (A ∪ B)ᶜ
  have split (D : Finset V) :
      3 * D.card = incidences G D A + incidences G D B + incidences G D C := by
    rw [← incidences_union_right G D A B disjoint,
      ← incidences_union_right G D (A ∪ B) C disjoint_compl_right]
    change 3 * D.card = incidences G D ((A ∪ B) ∪ (A ∪ B)ᶜ)
    rw [union_compl, incidences_univ G D cubic]
  have degA := split A
  have degB := split B
  rw [(incidences_self_eq_zero_iff G A).mpr indA, zero_add] at degA
  rw [(incidences_self_eq_zero_iff G B).mpr indB, add_zero,
    incidences_comm G B A] at degB
  have cover : ∀ a ∈ A, ∀ b, G.Adj a b → b ∈ B ∪ C := by
    intro a ha b adj
    by_cases hb : b ∈ B
    · exact mem_union_left C hb
    · have hnot : b ∉ A := fun ha' => indA ha ha' adj.ne adj
      exact mem_union_right _ (mem_compl.mpr (fun h => (mem_union.mp h).elim hnot hb))
  have grow := (expand A indA large (indep_lt_half G cubic nonbip indA)).trans
    (neighbor_count_le G cover)
  have growB (largeB : 2 ≤ B.card) : B.card + 3 ≤ A.card + incidences G B C := by
    apply (expand B indB largeB (indep_lt_half G cubic nonbip indB)).trans
    apply neighbor_count_le
    intro b hb a adj
    by_cases ha : a ∈ A
    · exact mem_union_left C ha
    · have hnot : a ∉ B := fun hb' => indB hb hb' adj.ne adj
      exact mem_union_right _ (mem_compl.mpr (fun h => (mem_union.mp h).elim ha hnot))
  dsimp only
  change 5 ≤ incidences G (A ∪ B) C ∧ _
  rw [incidences_union_left G A B C disjoint]
  change 5 ≤ incidences G A C + incidences G B C ∧
    (4 ≤ A.card + B.card → 6 ≤ incidences G A C + incidences G B C) ∧
    (incidences G A C + incidences G B C = 5 →
      A.card = 2 ∧ B.card = 1 ∧ incidences G A C = 4 ∧ incidences G B C = 1) ∧
    (5 ≤ A.card + B.card → incidences G A C + incidences G B C = 6 →
      A.card = B.card ∧ incidences G A C = 3 ∧ incidences G B C = 3)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro hsize
    by_cases hB : 2 ≤ B.card
    · have := growB hB
      omega
    · omega
  · intro hcut
    have hB : B.card < 2 := by
      by_contra! h
      have := growB h
      omega
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro hsize hcut
    have hB : 2 ≤ B.card := by omega
    have := growB hB
    exact ⟨by omega, by omega, by omega⟩

end Erdos64BipartiteShore

#print axioms Erdos64BipartiteShore.bipartite_shore_cut
