import Erdos64Parity

/-! Augment a high-vertex projection by disjoint three-vertex paths of cubic
vertices. Each path contributes one vertex and two edges, preserving 2v−e. -/

namespace Erdos64HighTriples
open Finset SimpleGraph
open scoped Classical
universe u

/-- Contract every supplier exactly once. The two disjoint embeddings ensure
that a projected cycle lifts to a simple cycle in the host. -/
private theorem contract_all {V L R : Type u} [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V) (apart : ∀ l r, front l ≠ back r)
    (pairs : R → Finset L) (size : ∀ r, (pairs r).card = 2)
    (adj : ∀ r l, l ∈ pairs r → G.Adj (front l) (back r)) (no4 : ¬ cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      Fintype.card W = Fintype.card L ∧ Q.edgeFinset.card = Fintype.card R ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ Q → cycleGraph (2*m) ⊑ G := by
  classical
  let rel (l : L) (r : R) := G.Adj (front l) (back r)
  let embed : Erdos64Parity.incidenceGraph rel →g G := ⟨Sum.elim front back, by
    rintro (x | x) (y | y) h
    · exact h.elim
    · exact h
    · exact (show G.Adj (front y) (back x) from h).symm
    · exact h.elim⟩
  have inj : Function.Injective embed := by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (front.injective h)
    · exact (apart x y h).elim
    · exact (apart y x h.symm).elim
    · exact congrArg Sum.inr (back.injective h)
  have contained : Erdos64Parity.incidenceGraph rel ⊑ G := ⟨embed.toCopy inj⟩
  let S := (univ : Finset L)
  obtain ⟨Q,deg,lift⟩ := Erdos64Parity.contract_pairs rel (fun h => no4 (h.trans contained)) S pairs
    (fun r l h => mem_filter.mpr ⟨mem_univ _,adj r l h⟩) (fun r _ => size r)
  have total : (∑ l : S, Q.degree l) = 2 * Fintype.card R := by
    calc
      _ = ∑ l : S, (univ.filter (fun r => l.val ∈ pairs r)).card := sum_congr rfl (fun l _ => deg l)
      _ = ∑ l ∈ S, (univ.filter (fun r => l ∈ pairs r)).card := by rw [← sum_attach S]; rfl
      _ = ∑ r : R, (pairs r).card := by
        simpa [S,bipartiteAbove,bipartiteBelow] using
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun l r => l ∈ pairs r) (s := S) (t := univ)
      _ = _ := by simp [size,Nat.mul_comm]
  rw [Q.sum_degrees_eq_twice_card_edges] at total
  exact ⟨S,inferInstance,Q,inferInstance,by simp [S],by omega,fun m hm h => (lift m hm h).trans contained⟩

/-- The front vertices are the old high vertices H and the new path centers P.
The back vertices are the original edge suppliers E and two endpoints per path.
All incidences of the augmented projection are checked in the original graph. -/
theorem augment {V H E P : Type u} [Fintype V] [Fintype H] [Fintype E] [Fintype P]
    (G : SimpleGraph V) (front : H ⊕ P ↪ V) (back : E ⊕ (P × Bool) ↪ V)
    (apart : ∀ l r, front l ≠ back r)
    (old : E → Finset H) (size : ∀ e, (old e).card = 2)
    (oldAdj : ∀ e h, h ∈ old e → G.Adj (front (.inl h)) (back (.inl e)))
    (label : P → Bool → H)
    (ends : ∀ p b, G.Adj (front (.inr p)) (back (.inr (p,b))) ∧
      G.Adj (front (.inl (label p b))) (back (.inr (p,b))))
    (less : Fintype.card H + Fintype.card P < Fintype.card V)
    (absent : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2^k) ⊑ G)
    (smaller : ∀ (W : Type u) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ K) :
    ∃ (W : Type u) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      Fintype.card W = Fintype.card H + Fintype.card P ∧
      Q.edgeFinset.card = Fintype.card E + 2 * Fintype.card P ∧
      (∀ m, 3 ≤ m → cycleGraph m ⊑ Q → cycleGraph (2*m) ⊑ G) ∧
      (∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ Q) ∧
      ∀ (X : Type u) [Fintype X] (K : SimpleGraph X) [DecidableRel K.Adj], K ⊑ Q → K.minDegree ≤ 2 := by
  classical
  let hi : H ↪ H ⊕ P := ⟨Sum.inl,Sum.inl_injective⟩
  let pairs (r : E ⊕ (P × Bool)) : Finset (H ⊕ P) := match r with
    | .inl e => (old e).map hi
    | .inr (p,b) => {Sum.inr p, Sum.inl (label p b)}
  have two (r) : (pairs r).card = 2 := by
    rcases r with e | ⟨p,b⟩ <;> simp [pairs,size]
  have edge (r l) (inside : l ∈ pairs r) : G.Adj (front l) (back r) := by
    rcases r with e | ⟨p,b⟩
    · obtain ⟨h,hh,rfl⟩ := mem_map.mp inside
      exact oldAdj e h hh
    · rcases mem_insert.mp inside with eq | eq
      · exact eq ▸ (ends p b).1
      · exact (mem_singleton.mp eq) ▸ (ends p b).2
  obtain ⟨W,fi,Q,dq,vertices,edges,lift⟩ := contract_all G front back apart pairs two edge
    (absent 2 (by decide))
  rw [Fintype.card_sum] at vertices
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Nat.mul_comm (Fintype.card P)] at edges
  have no (k : ℕ) (hk : 2 ≤ k) (hc : cycleGraph (2^k) ⊑ Q) : False := by
    apply absent (k+1) (by omega)
    rw [pow_succ,Nat.mul_comm]
    exact lift _ ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)) hc
  refine ⟨W,fi,Q,dq,vertices,edges,lift,no,?_⟩
  intro X _ K _ contains
  by_contra! large
  obtain ⟨copy⟩ := contains
  have cap := Fintype.card_le_of_injective copy copy.injective
  obtain ⟨k,hk,hc⟩ := smaller X K (by omega) (by omega)
  exact no k hk (hc.trans ⟨copy⟩)

/-- A maximal disjoint collection of triples gives L₁ ≤ 3L₀+e+5p. Combining
this with a census bound for the augmented order produces the host order bound. -/
theorem order_bound {n h e p d l₀ l₁ m : ℕ} (partition : n = h+e+l₀+l₁)
    (deficit : d+e = 2*h) (packing : l₁ ≤ 3*l₀+e+5*p) (cap : h+p ≤ m) :
    n+2*d ≤ 5*m+4*l₀ := by omega

/-- The five projected order cutoffs M(2),…,M(6) force a host of order ≤38. -/
theorem small_deficit_order {n d l₀ m : ℕ} (two : 2 ≤ d) (budget : d+l₀ ≤ 6)
    (size : n+2*d ≤ 5*m+4*l₀)
    (caps : (d=2 → m≤1) ∧ (d=3 → m≤3) ∧ (d=4 → m≤5) ∧ (d=5 → m≤8) ∧ (d=6 → m≤10)) :
    n ≤ 38 := by omega

end Erdos64HighTriples
