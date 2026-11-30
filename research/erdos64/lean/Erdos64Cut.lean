import Erdos64Majority
import Erdos64Polynomial
import Erdos64BipartiteProjection

/-! For a smallest counterexample, every nonempty vertex set has strictly
fewer outside vertices with three neighbors in that set than it has vertices. -/
namespace Erdos64Cut
open Finset SimpleGraph
open scoped Classical
universe u

/-- A cut with at least as many triple suppliers as endpoints gives an
original square or a smaller graph with minimum degree three. -/
theorem majority_of_smaller {V L R : Type u} [Fintype V] [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V)
    (apart : ∀ l r, front l ≠ back r) (size : Fintype.card L ≤ Fintype.card R)
    (three : 3 ≤ Fintype.card L) (triples : R → Fin 3 ↪ L)
    (edges : ∀ r i, G.Adj (front (triples r i)) (back r))
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  by_cases square : cycleGraph 4 ⊑ G
  · exact ⟨2,by decide,square⟩
  have nonemptyL : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ := nonemptyL
  obtain ⟨pairs, used, within, counts, degrees⟩ :=
    Erdos64Polynomial.exists_even_pairs_away_from triples a size
  have adjacent (r : R) (l : L) (h : l ∈ pairs r) : G.Adj (front l) (back r) := by
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (within r h)
    exact eq ▸ edges r i
  obtain ⟨W,finW,Q,nonemptyW,minimum,less,lift⟩ :=
    Erdos64BipartiteProjection.project_pairs G front back apart size three a pairs used
      adjacent counts degrees square
  obtain ⟨k,hk,copy⟩ := small W Q less (Q.le_minDegree_of_forall_le_degree 3 minimum)
  have lower : 3 ≤ 2^k := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)
  refine ⟨k+1,by omega,?_⟩
  rw [pow_succ,Nat.mul_comm (2^k) 2]
  exact lift (2^k) lower copy

/-- The strict cut inequality in any minimum-order counterexample. -/
theorem strict_cut {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (bad : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) (S : Finset V) (nonempty : S.Nonempty) :
    (univ.filter (fun v => v ∉ S ∧ 3 ≤ (G.neighborFinset v ∩ S).card)).card < S.card := by
  classical
  by_contra! many
  let B := univ.filter (fun v => v ∉ S ∧ 3 ≤ (G.neighborFinset v ∩ S).card)
  change S.card ≤ B.card at many
  have right (r : B) : r.val ∉ S ∧ 3 ≤ (G.neighborFinset r.val ∩ S).card :=
    (mem_filter.mp r.prop).2
  have build (r : B) : ∃ e : Fin 3 ↪ S, ∀ i, G.Adj (e i).val r.val := by
    obtain ⟨T, inside, count⟩ := exists_subset_card_eq (right r).2
    let index := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans count)).symm
    have subset (i : Fin 3) := Finset.mem_inter.mp (inside (index i).prop)
    refine ⟨⟨fun i => ⟨(index i).val,(subset i).2⟩,?_⟩,?_⟩
    · intro i j eq
      exact index.injective (Subtype.ext (congrArg (fun w : S => w.val) eq))
    · intro i
      exact ((G.mem_neighborFinset ..).mp (subset i).1).symm
  choose triples edge using build
  have nonemptyB : B.Nonempty := card_pos.mp ((card_pos.mpr nonempty).trans_le many)
  obtain ⟨v,hv⟩ := nonemptyB
  have order := Fintype.card_le_of_injective _ (triples ⟨v,hv⟩).injective
  apply bad
  exact majority_of_smaller G (Function.Embedding.subtype (fun x => x ∈ S))
    (Function.Embedding.subtype (fun x => x ∈ B))
    (fun l r eq => (right r).1 ((show l.val = r.val from eq) ▸ l.prop))
    (by simpa using many) (by simpa using order)
    triples edge small

/-- The same descent applies to any finite nonempty bipartite graph of minimum degree three. -/
theorem bipartite_of_smaller {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (bip : G.IsBipartite) (minimum : 3 ≤ G.minDegree)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨A,size,three,triples,adjacent⟩ := Erdos64Majority.exists_majority_triples G bip
    (fun v => minimum.trans (G.minDegree_le_degree v))
  exact majority_of_smaller G (Function.Embedding.subtype (fun x => x ∉ A))
    (Function.Embedding.subtype (fun x => x ∈ A))
    (fun l r eq => l.prop ((show r.val = l.val from eq.symm) ▸ r.prop)) size three triples adjacent small

end Erdos64Cut
