import CubeSemantics

/-! First three flips and endpoint distance of a 51-edge seven-cube trace. -/
namespace SnakeSAT
open Finset SimpleGraph SnakeInBox symmDiff

theorem ordered_triple_perm (a b c : Fin 7) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : Equiv.Perm (Fin 7), e a = 0 ∧ e b = 1 ∧ e c = 2 := by
  let f := Equiv.swap a (0 : Fin 7)
  have fa : f a = 0 := Equiv.swap_apply_left _ _
  have fb : f b ≠ 0 := by rw [← fa]; exact f.injective.ne hab.symm
  have fc : f c ≠ 0 := by rw [← fa]; exact f.injective.ne hac.symm
  let g := Equiv.swap (f b) (1 : Fin 7)
  have gb : g (f b) = 1 := Equiv.swap_apply_left _ _
  have g0 : g 0 = 0 := Equiv.swap_apply_of_ne_of_ne fb.symm (by decide)
  have gc0 : g (f c) ≠ 0 := by rw [← g0]; exact g.injective.ne fc
  have gc1 : g (f c) ≠ 1 := by rw [← gb]; exact g.injective.ne (f.injective.ne hbc.symm)
  let h := Equiv.swap (g (f c)) (2 : Fin 7)
  have hc : h (g (f c)) = 2 := Equiv.swap_apply_left _ _
  have h0 : h 0 = 0 := Equiv.swap_apply_of_ne_of_ne gc0.symm (by decide)
  have h1 : h 1 = 1 := Equiv.swap_apply_of_ne_of_ne gc1.symm (by decide)
  exact ⟨(f.trans g).trans h,by simpa only [Equiv.trans_apply,fa,g0] using h0,
    by simpa only [Equiv.trans_apply,gb] using h1,hc⟩

private theorem next_flip {x y : Finset (Fin 7)} (h : (Hypercube 7).Adj x y) :
    ∃ a : Fin 7, y = x ∆ {a} := by
  obtain ⟨a,ha⟩ := card_eq_one.mp (cubeAdj.mp h)
  exact ⟨a,by rw [← ha,symmDiff_symmDiff_cancel_left]⟩

theorem Trace.firstThree (t : Trace (Hypercube 7) 51) :
    ∃ a b c : Fin 7, t.vertex 1 = t.vertex 0 ∆ {a} ∧
      t.vertex 2 = t.vertex 1 ∆ {b} ∧ t.vertex 3 = t.vertex 2 ∆ {c} ∧
      ∃ e : Equiv.Perm (Fin 7), e a = 0 ∧ e b = 1 ∧ e c = 2 := by
  obtain ⟨a,ha⟩ := next_flip ((t.adjacent 0 1).2 (Or.inl rfl))
  obtain ⟨b,hb⟩ := next_flip ((t.adjacent 1 2).2 (Or.inl rfl))
  obtain ⟨c,hc⟩ := next_flip ((t.adjacent 2 3).2 (Or.inl rfl))
  have hab : a ≠ b := by
    rintro rfl
    have hh : t.vertex 2 = t.vertex 0 := by rw [hb,ha,symmDiff_symmDiff_cancel_right]
    exact (by decide : (2 : Fin 52) ≠ 0) (t.inj hh)
  have hbc : b ≠ c := by
    rintro rfl
    have hh : t.vertex 3 = t.vertex 1 := by rw [hc,hb,symmDiff_symmDiff_cancel_right]
    exact (by decide : (3 : Fin 52) ≠ 1) (t.inj hh)
  have hac : a ≠ c := by
    rintro rfl
    have hh : t.vertex 3 = t.vertex 0 ∆ {b} := by
      rw [hc,hb,ha,symmDiff_right_comm (t.vertex 0) {a} {b},symmDiff_symmDiff_cancel_right]
    have ha03 : (Hypercube 7).Adj (t.vertex 0) (t.vertex 3) := by
      rw [cubeAdj, hh, symmDiff_symmDiff_cancel_left]
      simp
    exact (by decide : ¬ ((0 : Fin 52).val+1=(3:Fin 52).val ∨ (3:Fin 52).val+1=(0:Fin 52).val))
      ((t.adjacent 0 3).1 ha03)
  exact ⟨a,b,c,ha,hb,hc,ordered_triple_perm a b c hab hac hbc⟩

theorem Trace.end_distances (t : Trace (Hypercube 7) 51) :
    let k := (t.vertex 51 ∆ t.vertex 0).card
    k=3 ∨ k=5 ∨ k=7 := by
  dsimp only
  have h := t.hamming_parity (51 : Fin 52)
  change (t.vertex 51 ∆ t.vertex 0).card % 2 = 1 at h
  have cap := Finset.card_le_univ (t.vertex 51 ∆ t.vertex 0)
  simp only [Fintype.card_fin] at cap
  have ne : (t.vertex 51 ∆ t.vertex 0).card ≠ 1 := by
    intro bad
    have hfalse := (t.adjacent 51 0).1 (cubeAdj.mpr bad)
    exact (by decide : ¬ ((51 : Fin 52).val+1=(0:Fin 52).val ∨ (0:Fin 52).val+1=(51:Fin 52).val)) hfalse
  omega

#print axioms Trace.firstThree
#print axioms Trace.end_distances
end SnakeSAT
