import Erdos64WeightedCut

/-! Weighted boundary inequalities for vertex-minimal Erdős–Gyárfás counterexamples. -/
namespace Erdos64WeightedNeighbors
open Finset SimpleGraph
open scoped Classical
universe u

/-- Each outside vertex with two neighbors in S counts once and each with
three or more counts twice. A minimum-order counterexample has total at most
twice the size of S minus two. -/
theorem cut {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (bad : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) (S : Finset V) (nonempty : S.Nonempty) :
    2 * (univ.filter (fun v => v ∉ S ∧ 3 ≤ (G.neighborFinset v ∩ S).card)).card +
      (univ.filter (fun v => v ∉ S ∧ (G.neighborFinset v ∩ S).card = 2)).card + 2 ≤
      2 * S.card := by
  classical
  let A := univ.filter (fun v => v ∉ S ∧ 3 ≤ (G.neighborFinset v ∩ S).card)
  let D := univ.filter (fun v => v ∉ S ∧ (G.neighborFinset v ∩ S).card = 2)
  let T := A ∪ D
  let N (r : T) : Finset S := univ.filter (fun l => G.Adj r.val l.val)
  let weak : Finset T := univ.filter (fun r => r.val ∈ D)
  have high {v} (h : v ∈ A) : v ∉ S ∧ 3 ≤ (G.neighborFinset v ∩ S).card :=
    (mem_filter.mp h).2
  have low {v} (h : v ∈ D) : v ∉ S ∧ (G.neighborFinset v ∩ S).card = 2 :=
    (mem_filter.mp h).2
  have sep : Disjoint A D := Finset.disjoint_left.mpr (fun v ha hd => by
    have := (high ha).2
    have := (low hd).2
    omega)
  have sizeT : Fintype.card T = A.card + D.card :=
    (Fintype.card_coe T).trans (card_union_of_disjoint sep)
  have sizeW : weak.card = D.card := by
    apply card_bij (fun r _ => r.val)
    · exact fun _ hr => (mem_filter.mp hr).2
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro v hv
      exact ⟨⟨v,mem_union_right _ hv⟩,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
  have count (r : T) : (N r).card = (G.neighborFinset r.val ∩ S).card := by
    apply card_bij (fun l _ => l.val)
    · exact fun l hl => mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ((mem_filter.mp hl).2),l.prop⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro v hv
      obtain ⟨adj,inside⟩ := mem_inter.mp hv
      exact ⟨⟨v,inside⟩,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset ..).mp adj⟩,rfl⟩
  have disjoint (l : S) (r : T) : l.val ≠ r.val := by
    intro eq
    have outside : r.val ∉ S :=
      (mem_union.mp r.prop).elim (fun h => (high h).1) (fun h => (low h).1)
    exact outside (eq ▸ l.prop)
  have two (r : T) : 2 ≤ (N r).card := by
    rw [count]
    exact (mem_union.mp r.prop).elim (fun h => (by decide : 2 ≤ 3).trans (high h).2)
      (fun h => (low h).2.ge)
  have ordinary (r : T) (outside : r ∉ weak) : 3 ≤ (N r).card := by
    rw [count]
    exact (high ((mem_union.mp r.prop).resolve_right (fun h => outside (mem_filter.mpr ⟨mem_univ _,h⟩)))).2
  change 2*A.card+D.card+2 ≤ 2*S.card
  by_contra! enough
  obtain ⟨a,ha⟩ := nonempty
  apply bad
  exact Erdos64WeightedCut.weighted_of_smaller G (Function.Embedding.subtype _)
    (Function.Embedding.subtype _) disjoint N weak ⟨a,ha⟩ two ordinary
    (fun _ _ h => ((mem_filter.mp h).2).symm)
    (by rw [Fintype.card_coe,sizeT,sizeW]; omega) small

end Erdos64WeightedNeighbors
