import Erdos64RainbowDescent

/-! Independent sets expand by at least three neighbors in the relevant range
in a minimum-order cubic counterexample to Erdős–Gyárfás. -/
namespace Erdos64Expansion
open SimpleGraph Finset Erdos64Parity
open scoped Classical
universe u

theorem independent_expansion_of_smaller_cubic {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (bad : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → Nonempty W → (∀ w, Q.degree w = 3) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q)
    (S : Finset V) (indep : G.IsIndepSet (S : Set V)) (two : 2 ≤ S.card)
    (half : 2 * S.card < Fintype.card V) : S.card + 3 ≤ (S.biUnion (fun v => G.neighborFinset v)).card := by
  classical
  by_contra! few
  let N := S.biUnion (fun v => G.neighborFinset v)
  have cross (s : S) (t : N) : s.val ≠ t.val := by
    intro eq
    obtain ⟨v,hv,ht⟩ := Finset.mem_biUnion.mp t.prop
    have adj := (G.mem_neighborFinset ..).mp ht
    have hts : t.val ∈ S := eq ▸ s.prop
    exact indep hv hts adj.ne adj
  let rel (s : S) (t : N) := G.Adj s.val t.val
  have left (s : S) : (univ.filter (rel s)).card = 3 := by
    rw [← cubic s.val, ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun t _ => t.val) ?_ (fun _ _ _ _ eq => Subtype.ext eq) ?_
    · intro t ht
      exact (G.mem_neighborFinset ..).mpr (mem_filter.mp ht).2
    · intro v hv
      have hn : v ∈ N := mem_biUnion.mpr ⟨s.val,s.prop,hv⟩
      exact ⟨⟨v,hn⟩,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset ..).mp hv⟩,rfl⟩
  have right (t : N) : (univ.filter (fun s => rel s t)).card ≤ 3 := by
    rw [← cubic t.val, ← G.card_neighborFinset_eq_degree]
    apply Finset.card_le_card_of_injOn (fun s : S => s.val)
    · intro s hs
      exact (G.mem_neighborFinset ..).mpr ((mem_filter.mp hs).2.symm)
    · exact fun _ _ _ _ eq => Subtype.ext eq
  let f : S ⊕ N → V := Sum.elim Subtype.val Subtype.val
  have inj : Function.Injective f := by
    rintro (s | t) (s' | t') eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · exact (cross s t' eq).elim
    · exact (cross s' t eq.symm).elim
    · exact congrArg Sum.inr (Subtype.ext eq)
  let hom : incidenceGraph rel →g G := ⟨f,by
    rintro (s | t) (s' | t') edge
    · exact edge.elim
    · exact edge
    · exact (show G.Adj s'.val t.val from edge).symm
    · exact edge.elim⟩
  have sub : incidenceGraph rel ⊑ G := ⟨hom.toCopy inj⟩
  have rowBound : Fintype.card N ≤ Fintype.card S + 2 := by
    simp only [Fintype.card_coe]
    change N.card < S.card + 3 at few
    omega
  obtain ⟨W,finW,Q,decQ,inhabited,bound,degree,absent⟩ :=
    Erdos64RainbowDescent.cubic_of_two_surplus rel (by simpa using two) rowBound left right
      (fun k hk copy => bad ⟨k,hk,copy.trans sub⟩)
  have less : Fintype.card W < Fintype.card V := bound.trans_lt (by simpa using half)
  obtain ⟨k,hk,copy⟩ := small W Q less inhabited degree
  exact absent k hk copy

theorem independent_expansion {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (bad : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q)
    (S : Finset V) (indep : G.IsIndepSet (S : Set V)) (two : 2 ≤ S.card)
    (half : 2 * S.card < Fintype.card V) : S.card + 3 ≤ (S.biUnion (fun v => G.neighborFinset v)).card :=
  independent_expansion_of_smaller_cubic G cubic bad (fun W _ Q _ less ne deg =>
    small W Q less (Q.le_minDegree_of_forall_le_degree 3 (fun w => (deg w).ge))) S indep two half

end Erdos64Expansion
