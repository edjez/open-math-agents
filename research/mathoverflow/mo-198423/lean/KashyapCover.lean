import KashyapOrthogonal

/-! Feasible counts and repeated enumerations of configurations. -/

namespace Kashyap.Cover

open Finset

/-- A finite enumeration covering all legal configurations gives an upper bound
on their total nonnegative weight, even when a configuration occurs repeatedly. -/
theorem sum_le_of_cover {T Ω : Type*} [Fintype T] [Fintype Ω]
    (legal : T → Prop) [DecidablePred legal] (w : T → ℚ) (f : Ω → T)
    (hw : ∀ x, 0 ≤ w x) (cover : ∀ x, legal x → ∃ i, f i = x) :
    (∑ x, if legal x then w x else 0) ≤ ∑ i, w (f i) := by
  classical
  rw [← Fintype.sum_fiberwise' f w]
  apply sum_le_sum
  intro x _
  split_ifs with hx
  · obtain ⟨i, hi⟩ := cover x hx
    exact single_le_sum (fun _ _ => hw x) (mem_univ (⟨i,hi⟩ : {i // f i = x}))
  · exact sum_nonneg (fun _ _ => hw x)

/-- In a balanced block, a feasible entry lies in the one-edge support. -/
theorem entry_bounds {E : Type*} (t : Multiset E) (m : ℕ) (b z : E → ℕ)
    (hcap : (t.map b).sum = 2*m) (hsel : (t.map z).sum = m)
    (hle : ∀ e ∈ t, z e ≤ b e) {e : E} (he : e ∈ t) :
    b e - m ≤ z e ∧ z e ≤ min (b e) m ∧ b e ≤ 2*m := by
  obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem he
  have hrest : (u.map z).sum ≤ (u.map b).sum :=
    Multiset.sum_map_le_sum_map _ _ (fun j hj => hle j (Multiset.mem_cons_of_mem hj))
  have hsingle := hle e (Multiset.mem_cons_self _ _)
  simp only [Multiset.map_cons, Multiset.sum_cons] at hcap hsel
  omega

theorem exists_entry_index {E : Type*} (t : Multiset E) (m : ℕ) (b z : E → ℕ)
    (hcap : (t.map b).sum = 2*m) (hsel : (t.map z).sum = m)
    (hle : ∀ e ∈ t, z e ≤ b e) {e : E} (he : e ∈ t) :
    ∃ x : Orthogonal.Index m (b e), Orthogonal.count m (b e) x = z e := by
  obtain ⟨hlo, hhi, hb⟩ := entry_bounds t m b z hcap hsel hle he
  exact Orthogonal.exists_count m (b e) (z e) hb (by omega) (by omega) (by omega)

/-- Every product of the binomial-ratio factors has nonnegative weight. -/
theorem ratio_prod_nonneg {E : Type*} (u : Multiset E) (n m : ℕ) (b z : E → ℕ) :
    0 ≤ (u.map fun e => (n.choose m : ℚ) *
      ((b e).choose (z e) : ℚ) / ((n - b e).choose (m - z e) : ℚ)).prod := by
  apply Multiset.prod_nonneg
  intro q hq
  obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp hq
  positivity

end Kashyap.Cover
