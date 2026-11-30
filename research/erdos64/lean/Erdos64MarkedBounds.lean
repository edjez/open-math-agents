import Erdos64MixedMarks
import Erdos64BipartiteBudget

/-! A quantitative projection allowing two marked vertices of either color. -/
namespace Erdos64MarkedBounds
open Finset SimpleGraph
open scoped Classical
universe u

/-- From a larger supplier class, one of two exceptional suppliers may be omitted.
When the sides are balanced, choose the orientation with at most one exception. -/
theorem choose_suppliers {R : Type u} [Fintype R] (m : ℕ) (D : Finset R)
    (enough : m ≤ Fintype.card R) (count : D.card ≤ 2)
    (room : m < Fintype.card R ∨ D.card ≤ 1) :
    ∃ U : Finset R, U.card = m ∧ ((univ : Finset U).filter (fun r => r.val ∈ D)).card ≤ 1 := by
  classical
  obtain ⟨pool,hcap,hfew⟩ : ∃ pool : Finset R, m ≤ pool.card ∧ (pool ∩ D).card ≤ 1 := by
    by_cases one : D.card ≤ 1
    · exact ⟨univ, by simpa using enough, by simpa using one⟩
    · obtain ⟨r,hr⟩ := card_pos.mp (show 0 < D.card by omega)
      have strict := room.resolve_right one
      refine ⟨univ.erase r, by simpa using (show m ≤ Fintype.card R - 1 by omega), ?_⟩
      have sub : univ.erase r ∩ D ⊆ D.erase r := by
        intro x hx
        obtain ⟨notr,hd⟩ := mem_inter.mp hx
        exact mem_erase.mpr ⟨(mem_erase.mp notr).1,hd⟩
      have := card_le_card sub
      rw [card_erase_of_mem hr] at this
      omega
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq hcap
  refine ⟨U,sz,le_trans ?_ hfew⟩
  apply card_le_card_of_injOn (fun r : U => r.val)
  · exact fun r hr => mem_inter.mpr ⟨sub r.prop,(mem_filter.mp hr).2⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq

/-- At most half the order, rounded down, is needed in projected edges. -/
theorem project {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (C : G.Coloring Bool) (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v) (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (z : W),
      H.edgeFinset.card ≤ Fintype.card V / 2 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  let V₀ (b : Bool) := {v : V // C v ≠ b}
  let V₁ (b : Bool) := {v : V // C v = b}
  have go (b : Bool) (balance : Fintype.card (V₀ b) ≤ Fintype.card (V₁ b))
      (choice : Fintype.card (V₀ b) < Fintype.card (V₁ b) ∨ b ≠ C s) :
      ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (z : W),
        H.edgeFinset.card ≤ Fintype.card V / 2 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
        ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
    let N (r : V₁ b) : Finset (V₀ b) := univ.filter (fun l => G.Adj l.val r.val)
    let D : Finset (V₁ b) := univ.filter (fun r => r.val = s ∨ r.val = t)
    have deg (r : V₁ b) : (N r).card = G.degree r.val := by
      rw [← G.card_neighborFinset_eq_degree]
      refine card_bij (fun l _ => l.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
      · exact fun l h => (G.mem_neighborFinset ..).mpr (mem_filter.mp h).2.symm
      · intro v hv
        have edge := (G.mem_neighborFinset ..).mp hv
        have other : C v ≠ b := fun e => C.valid edge (r.prop.trans e.symm)
        exact ⟨⟨v, other⟩, mem_filter.mpr ⟨mem_univ _, edge.symm⟩, rfl⟩
    have all2 (r : V₁ b) : 2 ≤ (N r).card := by
      rw [deg]
      by_cases hs : r.val = s
      · exact hs ▸ ds
      by_cases ht : r.val = t
      · exact ht ▸ dt
      exact (by decide : 2 ≤ 3).trans (ordinary _ hs ht)
    have regular (r : V₁ b) (outside : r ∉ D) : 3 ≤ (N r).card := by
      rw [deg]
      apply ordinary <;> intro e <;> exact outside (by simp [D,e])
    have count : D.card ≤ 2 := by
      apply le_trans _ (Finset.card_insert_le s {t} |>.trans (by simp))
      apply card_le_card_of_injOn (fun r : V₁ b => r.val)
      · intro r hr
        change r.val ∈ ({s, t} : Finset V)
        simpa only [mem_insert, mem_singleton] using (mem_filter.mp hr).2
      · exact fun _ _ _ _ eq => Subtype.ext eq
    have sides : Fintype.card (V₁ b) + Fintype.card (V₀ b) = Fintype.card V :=
      (Fintype.card_sum ..).symm.trans (Fintype.card_congr (Equiv.sumCompl (fun v => C v = b)))
    obtain ⟨a⟩ : Nonempty (V₀ b) := by
      by_cases hs : C s = b
      · obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (G.neighborFinset s).card by
          rw [card_neighborFinset_eq_degree]; omega)
        have edge := (G.mem_neighborFinset ..).mp hv
        exact ⟨⟨v, fun e => C.valid edge (hs.trans e.symm)⟩⟩
      · exact ⟨⟨s, hs⟩⟩
    have selectRoom : Fintype.card (V₀ b) < Fintype.card (V₁ b) ∨ D.card ≤ 1 := by
      rcases choice with lt | outside
      · exact Or.inl lt
      · have only (r : V₁ b) (hr : r ∈ D) : r.val = t :=
          ((mem_filter.mp hr).2).resolve_left (fun eq => outside (r.prop.symm.trans (congrArg C eq)))
        exact Or.inr (Finset.card_le_one.mpr
          (fun r hr q hq => Subtype.ext ((only r hr).trans (only q hq).symm)))
    obtain ⟨U,size,selected⟩ := choose_suppliers _ D balance count selectRoom
    have hU := (Fintype.card_coe U).trans size
    let D' : Finset U := univ.filter (fun r => r.val ∈ D)
    have few : D'.card ≤ 1 := by
      convert selected using 1
      apply congrArg Finset.card
      ext r
      simp [D']
    have room : 2 * Fintype.card (V₀ b) + D'.card < 2 * Fintype.card U + 2 := by
      omega
    obtain ⟨P, active, sub, shape, degrees⟩ := Erdos64MixedMarks.select_weighted_pairs
      (fun r : U => N r.val) D' a (fun r => all2 r.val)
      (fun r hr => regular r.val (fun hd => hr (mem_filter.mpr ⟨mem_univ _,hd⟩))) room
    let front : V₀ b ↪ V := Function.Embedding.subtype _
    let back : U ↪ V := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
    have apart (l : V₀ b) (r : U) : front l ≠ back r :=
      fun h => l.prop ((congrArg C h).trans r.val.prop)
    obtain ⟨W,fw,H,dh,z,cap,low,away,lift⟩ := Erdos64BipartiteBudget.contract_budget
      G front back apart a P active (fun r l h => (mem_filter.mp (sub r h)).2) shape degrees no4
    exact ⟨W,fw,H,dh,z,cap.trans (by omega),low,away,lift⟩
  let b := C s
  by_cases lt : Fintype.card (V₀ b) < Fintype.card (V₁ b)
  · exact go b lt.le (Or.inl lt)
  · have h0 : Fintype.card (V₀ (!b)) = Fintype.card (V₁ b) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun v => by cases hv : C v <;> cases b <;> decide)
    have h1 : Fintype.card (V₁ (!b)) = Fintype.card (V₀ b) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun v => by cases hv : C v <;> cases b <;> decide)
    apply go (!b) (by omega) (Or.inr ?_)
    change (!b) ≠ b
    cases b <;> decide


/-- Every bounded one-defect result through L transfers to a two-mark bipartite
result through 2 floor((3L+1)/2) + 1. The returned cycle length is explicit. -/
theorem marked_of_near {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (C : G.Coloring Bool) (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v) (L : ℕ)
    (size : Fintype.card V ≤ 2 * ((3*L+1)/2) + 1)
    (near : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
      Fintype.card W ≤ L → 2 ≤ H.degree z → (∀ w ≠ z, 3 ≤ H.degree w) →
      cycleGraph 4 ⊑ H ∨ cycleGraph 8 ⊑ H ∨ cycleGraph 16 ⊑ H) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  classical
  by_cases four : cycleGraph 4 ⊑ G
  · exact Or.inl four
  obtain ⟨W,fw,H,dh,z,edges,low,away,lift⟩ := project G s t C ds dt ordinary four
  have bound : 3 * Fintype.card W ≤ 2 * H.edgeFinset.card + 1 := by
    by_cases two : H.degree z = 2
    · have eq := Erdos64BipartiteBudget.sum_excess H z two away
      omega
    · have three (w : W) : 3 ≤ H.degree w := by
        by_cases eq : w = z
        · subst w; omega
        · exact away w eq
      have : 3 * Fintype.card W ≤ 2 * H.edgeFinset.card := calc
        _ = ∑ _w : W, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ w, H.degree w := sum_le_sum (fun w _ => three w)
        _ = _ := H.sum_degrees_eq_twice_card_edges
      omega
  rcases near W H z (by omega) low away with h | h | h
  · exact Or.inr (Or.inl (lift 4 (by decide) h))
  · exact Or.inr (Or.inr (Or.inl (lift 8 (by decide) h)))
  · exact Or.inr (Or.inr (Or.inr (lift 16 (by decide) h)))

end Erdos64MarkedBounds
