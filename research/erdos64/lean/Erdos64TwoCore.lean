import Mathlib

/-! Pruning leaves while keeping at most two degree defects. -/

namespace Erdos64TwoCore
open Finset SimpleGraph
open scoped Classical
universe u

private theorem remove_non_neighbor {X : Type u} [Fintype X] (G : SimpleGraph X)
    [DecidableRel G.Adj] (a : X) (x : {v : X // v ≠ a}) (na : ¬G.Adj x.val a) :
    (G.induce {v | v ≠ a}).degree x = G.degree x.val := by
  classical
  let S : Set X := {v | v ≠ a}
  have h := G.map_neighborFinset_induce (s := S) x
  have eq : G.neighborFinset x.val ∩ S.toFinset = G.neighborFinset x.val := by
    apply inter_eq_left.mpr
    intro y hy
    apply Set.mem_toFinset.mpr
    change y ≠ a
    exact fun e => na (Eq.mp (congrArg (G.Adj x.val) e) ((G.mem_neighborFinset ..).mp hy))
  rw [eq] at h
  exact (by simpa only [card_map, card_neighborFinset_eq_degree] using congrArg Finset.card h)

/-- Removing isolated vertices and leaves preserves a budget of at most two exceptional vertices. -/
theorem prune_exempt (t : ℕ) (small : t ≤ 2) (n : ℕ) : ∀ {X : Type u} [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (D : Finset X), Fintype.card X = n → 3 ≤ n → D.card ≤ t →
    (∀ x ∉ D, 3 ≤ G.degree x) →
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (M : Finset W),
      3 ≤ Fintype.card W ∧ M.card ≤ t ∧ (∀ w, 2 ≤ H.degree w) ∧
      (∀ w ∉ M, 3 ≤ H.degree w) ∧ H ⊑ G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X fx G dg D hn large cap normal
    classical
    by_cases done : ∀ x, 2 ≤ G.degree x
    · exact ⟨X, fx, G, dg, D, hn ▸ large, cap, done, normal, .refl G⟩
    push Not at done
    obtain ⟨v, dv⟩ := done
    have marked : v ∈ D := by by_contra h; have := normal v h; omega
    obtain ⟨old, -, outside⟩ := exists_mem_notMem_of_card_lt_card
      (show D.card < (univ : Finset X).card by rw [card_univ]; omega)
    have degree := normal old outside
    have order := G.degree_lt_card_verts old
    let Y := {y : X // y ≠ v}
    let H := G.induce {y | y ≠ v}
    let E := (D.erase v) ∪ G.neighborFinset v
    let M : Finset Y := univ.filter (fun y => y.val ∈ E)
    have bound : M.card ≤ t := by
      have le : M.card ≤ E.card := by
        apply card_le_card_of_injOn Subtype.val (fun y h => (mem_filter.mp h).2)
        exact fun _ _ _ _ eq => Subtype.ext eq
      have ue := card_union_le (D.erase v) (G.neighborFinset v)
      rw [card_erase_of_mem marked, card_neighborFinset_eq_degree] at ue
      change M.card ≤ (D.erase v ∪ G.neighborFinset v).card at le
      have positive := card_pos.mpr (show D.Nonempty from ⟨v,marked⟩)
      omega
    have reg (y : Y) (hy : y ∉ M) : 3 ≤ H.degree y := by
      have no : y.val ∉ E := fun h => hy (mem_filter.mpr ⟨mem_univ _, h⟩)
      have old : y.val ∉ D := fun h => no (mem_union_left _ (mem_erase.mpr ⟨y.prop,h⟩))
      have na : ¬G.Adj y.val v := fun h => no (mem_union_right _ ((G.mem_neighborFinset ..).mpr h.symm))
      have same := remove_non_neighbor G v y na
      exact (normal _ old).trans (same.symm.trans
        (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _))).le
    have cardY : Fintype.card Y = n - 1 := by
      change Fintype.card {y : X // ¬y = v} = _
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn]
    obtain ⟨W, fw, Q, dq, T, sz, tc, lo, away, sub⟩ :=
      ih (n-1) (by omega) H M cardY (by omega) bound reg
    exact ⟨W, fw, Q, dq, T, sz, tc, lo, away, sub.trans (SimpleGraph.Embedding.induce _).isContained⟩

/-- Pruning two marked receivers retains a graph of order at most (2B+2)/3
when the original graph has at most B edges. -/
theorem two_core_edge_bound {X : Type u} [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (D : Finset X) (large : 3 ≤ Fintype.card X) (cap : D.card ≤ 2)
    (normal : ∀ x ∉ D, 3 ≤ G.degree x) (B : ℕ) (edges : G.edgeFinset.card ≤ B) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (M : Finset W),
      3 ≤ Fintype.card W ∧ 3 * Fintype.card W ≤ 2 * B + 2 ∧ M.card ≤ 2 ∧
      (∀ w, 2 ≤ H.degree w) ∧ (∀ w ∉ M, 3 ≤ H.degree w) ∧ H ⊑ G := by
  classical
  obtain ⟨W, fw, H, dh, M, sz, mc, lo, away, sub⟩ := prune_exempt 2 le_rfl _ G D rfl large cap normal
  obtain ⟨f⟩ := sub
  have hedge := Fintype.card_le_of_embedding f.mapEdgeSet
  rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeSet] at hedge
  have lower : ∑ w : W, (if w ∈ M then 2 else 3) ≤ ∑ w, H.degree w := by
    apply sum_le_sum
    intro w _
    by_cases h : w ∈ M <;> simp [h,lo,away]
  have total : ∑ w : W, (if w ∈ M then 2 else 3) = 2*M.card + 3*(Fintype.card W - M.card) := by
    have yes : univ.filter (fun w : W => w ∈ M) = M := by ext; simp
    have no : univ.filter (fun w : W => w ∉ M) = Mᶜ := by ext; simp
    simp only [sum_ite, sum_const, nsmul_eq_mul, yes, no, card_compl]
    simp [Nat.mul_comm]
  rw [total, H.sum_degrees_eq_twice_card_edges] at lower
  exact ⟨W, fw, H, dh, M, sz, by omega, mc, lo, away, ⟨f⟩⟩

/-- A finite simple graph with at most two marked vertices, at least three vertices
and at most 31 edges contains a nonempty order-21 subgraph of minimum degree two
with at most two degree-two vertices. Every unmarked input vertex must have degree three or more. -/
theorem two_core_21 {X : Type u} [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (D : Finset X) (large : 3 ≤ Fintype.card X) (cap : D.card ≤ 2)
    (normal : ∀ x ∉ D, 3 ≤ G.degree x) (edges : G.edgeFinset.card ≤ 31) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (M : Finset W),
      3 ≤ Fintype.card W ∧ Fintype.card W ≤ 21 ∧ M.card ≤ 2 ∧
      (∀ w, 2 ≤ H.degree w) ∧ (∀ w ∉ M, 3 ≤ H.degree w) ∧ H ⊑ G := by
  obtain ⟨W,fw,H,dh,M,large',bound,marks,low,away,sub⟩ :=
    two_core_edge_bound G D large cap normal 31 edges
  exact ⟨W,fw,H,dh,M,large',by omega,marks,low,away,sub⟩

end Erdos64TwoCore
