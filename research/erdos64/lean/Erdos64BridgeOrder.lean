import Erdos64SeparatorOrders
import Erdos64SmallFiniteCertificate

/-! An actual bridge in a finite simple graph with minimum degree three
has one degree exception on each bank after deletion. -/
namespace Erdos64BridgeOrder
open SimpleGraph Finset Erdos64SeparatorOrders
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem bridge_order (P : ∀ {W : Type u}, SimpleGraph W → Prop)
    (lift : ∀ {W X : Type u} {H : SimpleGraph W} {K : SimpleGraph X}, H ⊑ K → P H → P K)
    (bad : ¬P G) (minimum : ∀ v, 3 ≤ G.degree v) {L : ℕ} (checked : Checked P L 1)
    {a b : V} (_adj : G.Adj a b) (bridge : G.IsBridge s(a,b)) : 2*L+2 ≤ Fintype.card V := by
  classical
  let J := G.deleteEdges {s(a,b)}
  let A (z : V) := univ.filter (fun v => J.Reachable z v)
  have member (z v : V) : v ∈ A z ↔ J.Reachable z v := by simp [A]
  have separate : ¬J.Reachable a b := bridge
  have dis : Disjoint (A a) (A b) := by
    apply Finset.disjoint_left.mpr
    exact fun v ha hb => separate (((member _ _).mp ha).trans ((member _ _).mp hb).symm)
  have bank (z w : V) (same : s(z,w) = s(a,b)) (zw : ¬J.Reachable z w) :
      1 < (A z).card ∧ ∀ x ∈ A z, x ∉ ({z} : Finset V) → G.neighborSet x ⊆ (A z : Set V) := by
    have minimum' := minimum z
    have er := pred_card_le_card_erase (s := G.neighborFinset z) (a := w)
    rw [card_neighborFinset_eq_degree] at er
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((G.neighborFinset z).erase w).card by omega)
    obtain ⟨yw,ey⟩ := mem_erase.mp hy
    have zy := (G.mem_neighborFinset ..).mp ey
    have edge : J.Adj z y := by
      apply deleteEdges_adj.mpr
      refine ⟨zy,?_⟩
      rw [Set.mem_singleton_iff,← same,Sym2.eq_iff]
      rintro (e|e)
      · exact yw e.2
      · exact zy.ne e.2.symm
    have pair : ({z,y} : Finset V) ⊆ A z := by
      intro x hx
      rcases (show x = z ∨ x = y by simpa using hx) with rfl|rfl
      · exact (member _ _).mpr (Reachable.refl _)
      · exact (member _ _).mpr edge.reachable
    have lower : 2 ≤ (A z).card := by simpa [zy.ne] using card_le_card pair
    refine ⟨by omega,?_⟩
    intro x hx outside y xy
    have zx := (member _ _).mp hx
    have xz : x ≠ z := by simpa using outside
    have xw : x ≠ w := fun e => zw (e ▸ zx)
    have e : J.Adj x y := by
      refine deleteEdges_adj.mpr ⟨xy,?_⟩
      rw [Set.mem_singleton_iff,← same,Sym2.eq_iff]
      rintro (h|h)
      · exact xz h.1
      · exact xw h.1
    exact (member _ _).mpr (zx.trans e.reachable)
  obtain ⟨na,ca⟩ := bank a b rfl separate
  obtain ⟨nb,cb⟩ := bank b a (Sym2.eq_swap ..) (fun p => separate p.symm)
  have ord := edge_cut_order G P lift bad minimum (by decide) (by decide)
    checked checked (A a) (A b) {a} {b} dis na nb (by simp) (by simp) ca cb
  omega

/-- The kernel-checked one-defect theorem through 21 gives an unconditional
4-, 8- or 16-cycle in a graph with an actual bridge through order 43. -/
theorem bridge_through_43 (minimum : ∀ v, 3 ≤ G.degree v)
    (bound : Fintype.card V ≤ 43) {a b : V} (adj : G.Adj a b) (bridge : G.IsBridge s(a,b)) :
    Erdos64SmallEnumeration.HasForbidden G := by
  classical
  by_contra absent
  have finite : Checked (fun H => Erdos64SmallEnumeration.HasForbidden H) 21 1 :=
    checked_one _ 21 (fun _ _ J _ w size low reg =>
      Erdos64SmallFiniteCertificate.markedDegree J w size low reg)
  have order := bridge_order G (fun H => Erdos64SmallEnumeration.HasForbidden H) (by
    intro W X H K sub good
    rcases good with c|c|c
    · exact Or.inl (c.trans sub)
    · exact Or.inr (Or.inl (c.trans sub))
    · exact Or.inr (Or.inr (c.trans sub))) absent minimum finite adj bridge
  omega

end Erdos64BridgeOrder
