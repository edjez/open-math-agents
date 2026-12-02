import OMAReductions.R_Erdos64_erdos_64_R5

/-!
# Bipartite shores and weighted cuts in Erdős 64

Apply the weighted bound to each color separately. Every missing unit of
charge at a vertex of the other color requires an edge leaving the shore.
Adding the two inequalities gives the four-edge threshold and retains any
charge contributed by outside vertices.

At four edges, capping the shore by a single new vertex can change the cycle
spectrum. For example, use the Heawood graph on points 0–6 and lines 7–13,
where point i is incident to line 7+j when i-j modulo 7 is 0, 1 or 3. Delete
edges (0,7) and (2,9). Take the Petersen graph on 14–23 with the outer
pentagon 14–18, the inner pentagram 19–23, and spokes from 14+i to 19+i.
Delete edges (14,15) and (16,17). Join the pieces by (0,14), (2,16), (7,15),
and (9,17).

The host has no four-cycle. Its two pieces have none and a crossing square
would require two adjacent ports in the Heawood piece, where the four ports
are independent. Capping that piece creates the square 14–cap–17–18–14.
The example satisfies the weighted inequality by exhaustive enumeration of
receiver masks: sum min(2, max(0, popcount(neighbors[v] & mask) - 1)) over
vertices absent from each nonzero mask and compare to 2*popcount(mask)-2.
This enumeration is separate from the Lean proofs below.
-/

namespace Erdos64WeightedBipartiteShore

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Neighbors of a vertex in the indicated finite set. -/
noncomputable def localDegree (G : SimpleGraph V) (A : Finset V) (v : V) : ℕ :=
  (A.filter (G.Adj v)).card

/-- An outside vertex contributes zero, one, or two according as it has at
most one, exactly two, or at least three neighbors in the receiver set. -/
noncomputable def charge (G : SimpleGraph V) (A : Finset V) (v : V) : ℕ :=
  min 2 (localDegree G A v - 1)

/-- The weighted cut bound in the mixed-degree Erdős 64 reduction. -/
def WeightedCut (G : SimpleGraph V) : Prop :=
  ∀ A : Finset V, A.Nonempty → (∑ v ∈ Aᶜ, charge G A v) + 2 ≤ 2 * A.card

/-- Converts the two coefficient counts in R5.H2 into vertex charges. -/
theorem weightedCut_of_R5 (G : SimpleGraph V)
    (h : ∀ A : Finset V, A.Nonempty →
      2 * (univ.filter (fun v => v ∉ A ∧ 3 ≤ (G.neighborFinset v ∩ A).card)).card +
        (univ.filter (fun v => v ∉ A ∧ (G.neighborFinset v ∩ A).card = 2)).card + 2 ≤
        2 * A.card) : WeightedCut G := by
  intro A nonempty
  have count (v : V) : localDegree G A v = (G.neighborFinset v ∩ A).card := by
    unfold localDegree
    congr 1
    ext u
    simp [and_comm]
  have charges :
      (∑ v ∈ Aᶜ, charge G A v) =
        2 * (univ.filter (fun v => v ∉ A ∧ 3 ≤ (G.neighborFinset v ∩ A).card)).card +
          (univ.filter (fun v => v ∉ A ∧ (G.neighborFinset v ∩ A).card = 2)).card := by
    calc
      _ = ∑ v ∈ Aᶜ,
          ((if 3 ≤ (G.neighborFinset v ∩ A).card then 2 else 0) +
           (if (G.neighborFinset v ∩ A).card = 2 then 1 else 0)) := by
        apply sum_congr rfl
        intro v _
        unfold charge
        rw [count]
        split_ifs <;> omega
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, ← sum_filter]
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm _ (2 : ℕ), mul_one]
        have large : Aᶜ.filter (fun v => 3 ≤ (G.neighborFinset v ∩ A).card) =
            univ.filter (fun v => v ∉ A ∧ 3 ≤ (G.neighborFinset v ∩ A).card) := by
          ext v
          simp
        have two : Aᶜ.filter (fun v => (G.neighborFinset v ∩ A).card = 2) =
            univ.filter (fun v => v ∉ A ∧ (G.neighborFinset v ∩ A).card = 2) := by
          ext v
          simp
        rw [large, two]
  rw [charges]
  exact h A nonempty

/-- The number of edges from a set of vertices to an exterior set disjoint
from it. -/
noncomputable def exitCount (G : SimpleGraph V) (A C : Finset V) : ℕ :=
  ∑ v ∈ A, localDegree G C v

private theorem complement_split {A B : Finset V} (apart : Disjoint A B) :
    Aᶜ = B ∪ (A ∪ B)ᶜ := by
  ext v
  simp only [mem_compl, mem_union]
  have dis : v ∈ A → v ∈ B → False := fun ha hb => Finset.disjoint_left.mp apart ha hb
  tauto

private theorem degree_partition (G : SimpleGraph V) {A B : Finset V} (v : V)
    (indB : G.IsIndepSet (B : Set V)) (hv : v ∈ B) :
    G.degree v = localDegree G A v + localDegree G (A ∪ B)ᶜ v := by
  have hb : B.filter (G.Adj v) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hu, adj⟩ := mem_filter.mp hu
    exact indB hv hu adj.ne adj
  have cover : (univ.filter (G.Adj v)) = A.filter (G.Adj v) ∪
      ((A ∪ B)ᶜ).filter (G.Adj v) := by
    have hu : (univ : Finset V) = A ∪ B ∪ (A ∪ B)ᶜ := (union_compl _).symm
    rw [hu, filter_union, filter_union, hb, union_empty]
  have separate : Disjoint (A.filter (G.Adj v)) (((A ∪ B)ᶜ).filter (G.Adj v)) :=
    Finset.disjoint_left.mpr (fun _ x y => (mem_compl.mp (mem_filter.mp y).1)
      (mem_union_left _ (mem_filter.mp x).1))
  have total : (univ.filter (G.Adj v)) = G.neighborFinset v := by ext u; simp
  rw [← G.card_neighborFinset_eq_degree, ← total, cover, card_union_of_disjoint separate]
  rfl

private theorem charge_bound (G : SimpleGraph V) (minimum : ∀ v, 3 ≤ G.degree v)
    {A B : Finset V} (indB : G.IsIndepSet (B : Set V)) :
    2 * B.card ≤ (∑ v ∈ B, charge G A v) + exitCount G B (A ∪ B)ᶜ := by
  calc
    _ = ∑ _v ∈ B, (2 : ℕ) := by simp [mul_comm]
    _ ≤ ∑ v ∈ B, (charge G A v + localDegree G (A ∪ B)ᶜ v) := by
      apply sum_le_sum
      intro v hv
      have deg := minimum v
      rw [degree_partition (A := A) G v indB hv] at deg
      unfold charge
      omega
    _ = _ := by rw [sum_add_distrib, exitCount]

private theorem one_color_bound (G : SimpleGraph V) (minimum : ∀ v, 3 ≤ G.degree v)
    (cut : WeightedCut G) {A B : Finset V} (apart : Disjoint A B)
    (indB : G.IsIndepSet (B : Set V)) (nonempty : A.Nonempty) :
    2 * B.card + 2 + (∑ v ∈ (A ∪ B)ᶜ, charge G A v) ≤
      2 * A.card + exitCount G B (A ∪ B)ᶜ := by
  have w := cut A nonempty
  rw [complement_split apart, sum_union] at w
  · have q := charge_bound (A := A) G minimum indB
    omega
  · exact Finset.disjoint_left.mpr (fun _ x y => (mem_compl.mp y) (mem_union_right _ x))

/-- In the weighted-cut case of Erdős 64, any induced bipartite shore with
both colors present has at least four outgoing edges. Equality forces the
indicated color counts and a split of either two plus two or four plus zero
in the boundary. Each external vertex can then meet each color only once. -/
theorem weighted_bipartite_shore_cut (G : SimpleGraph V)
    (minimum : ∀ v, 3 ≤ G.degree v) (weighted : WeightedCut G)
    {A B : Finset V} (apart : Disjoint A B)
    (indA : G.IsIndepSet (A : Set V)) (indB : G.IsIndepSet (B : Set V))
    (nonemptyA : A.Nonempty) (nonemptyB : B.Nonempty) (ordered : B.card ≤ A.card) :
    let C := (A ∪ B)ᶜ
    let x := exitCount G A C
    let y := exitCount G B C
    4 + (∑ v ∈ C, charge G A v) + (∑ v ∈ C, charge G B v) ≤ x + y ∧ (x + y = 4 →
      ((A.card = B.card ∧ x = 2 ∧ y = 2) ∨ (A.card = B.card + 1 ∧ x = 4 ∧ y = 0)) ∧
      ∀ v ∈ C, localDegree G A v ≤ 1 ∧ localDegree G B v ≤ 1) := by
  let C := (A ∪ B)ᶜ
  have inB := one_color_bound G minimum weighted apart indB nonemptyA
  have inA := one_color_bound G minimum weighted apart.symm indA nonemptyB
  rw [Finset.union_comm B A] at inA
  change 2 * B.card + 2 + (∑ v ∈ C, charge G A v) ≤
    2 * A.card + exitCount G B C at inB
  change 2 * A.card + 2 + (∑ v ∈ C, charge G B v) ≤
    2 * B.card + exitCount G A C at inA
  change 4 + (∑ v ∈ C, charge G A v) + (∑ v ∈ C, charge G B v) ≤
    exitCount G A C + exitCount G B C ∧
    (exitCount G A C + exitCount G B C = 4 → _)
  refine ⟨by omega, ?_⟩
  intro eq
  refine ⟨?_, ?_⟩
  · change
      (A.card = B.card ∧ exitCount G A C = 2 ∧ exitCount G B C = 2) ∨
        (A.card = B.card + 1 ∧ exitCount G A C = 4 ∧ exitCount G B C = 0)
    omega
  have za : (∑ v ∈ C, charge G A v) = 0 := by omega
  have zb : (∑ v ∈ C, charge G B v) = 0 := by omega
  intro v hv
  have localA : charge G A v = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp za v hv
  have localB : charge G B v = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zb v hv
  unfold charge at localA localB
  omega

/-- Induction step for the root Erdős 64 conjecture. If a bipartite induced
shore has both colors present and at most three outgoing edges, solving
the conjecture at every smaller order suffices for the host graph. -/
theorem dyadic_of_small_bipartite_shore {V : Type u} [Fintype V] (G : SimpleGraph V)
    (minimum : 3 ≤ G.minDegree)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q)
    {A B : Finset V} (apart : Disjoint A B)
    (indA : G.IsIndepSet (A : Set V)) (indB : G.IsIndepSet (B : Set V))
    (nonemptyA : A.Nonempty) (nonemptyB : B.Nonempty)
    (boundary : exitCount G A (A ∪ B)ᶜ + exitCount G B (A ∪ B)ᶜ ≤ 3) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  classical
  by_contra bad
  have weighted := weightedCut_of_R5 G (Erdos64WeightedNeighbors.cut G bad small)
  have degrees (v : V) : 3 ≤ G.degree v := minimum.trans (G.minDegree_le_degree v)
  have left := one_color_bound G degrees weighted apart indB nonemptyA
  have right := one_color_bound G degrees weighted apart.symm indA nonemptyB
  rw [Finset.union_comm B A] at right
  omega

end Erdos64WeightedBipartiteShore

#print axioms Erdos64WeightedBipartiteShore.weighted_bipartite_shore_cut
#print axioms Erdos64WeightedBipartiteShore.weightedCut_of_R5
#print axioms Erdos64WeightedBipartiteShore.dyadic_of_small_bipartite_shore
