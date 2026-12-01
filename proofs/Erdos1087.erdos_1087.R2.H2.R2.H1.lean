import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R2

-- Credit: @edjez. The three edges give three members of the distance set.
theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R2_H2_R2.H1 := by
  intro X inst S hcard hsmall
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := Finset.card_eq_three.mp hcard
  have ha : a ∈ S := by simp [hS]
  have hb : b ∈ S := by simp [hS]
  have hc : c ∈ S := by simp [hS]
  by_cases h : dist a b = dist a c
  · exact ⟨a, ha, b, hb, c, hc, hab, hac, hbc, h⟩
  by_cases h' : dist a b = dist b c
  · exact ⟨b, hb, a, ha, c, hc, hab.symm, hbc, hac, (dist_comm b a).trans h'⟩
  by_cases h'' : dist a c = dist b c
  · exact ⟨c, hc, a, ha, b, hb, hac.symm, hbc.symm, hab,
      (dist_comm c a).trans (h''.trans (dist_comm b c))⟩
  have edge (x y : X) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
      dist x y ∈ distanceSet S :=
    Finset.mem_image.mpr ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
  have sub : {dist a b, dist a c, dist b c} ⊆ distanceSet S := by
    simpa [Finset.insert_subset_iff] using
      And.intro (edge a b ha hb hab) (And.intro (edge a c ha hc hac) (edge b c hb hc hbc))
  have lower := Finset.card_le_card sub
  have three : ({dist a b, dist a c, dist b c} : Finset ℝ).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, h, h', h'', rfl⟩
  rw [three] at lower
  rw [hcard] at hsmall
  change (distanceSet S).card < 3 at hsmall
  omega
