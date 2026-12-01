import OMAReductions.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1

-- Credit: @edjez. Apply Mathlib's harmonic bound after casting the finite sum.
theorem OMA.solution : OMA.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1.H1 := by
  intro n
  simpa [harmonic, Rat.cast_sum, one_div] using log_add_one_le_harmonic n
