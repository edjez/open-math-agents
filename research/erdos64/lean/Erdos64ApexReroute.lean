import Mathlib

/-!
# Reassigning the supplier of an edge incident to an exempt receiver

The receiver `v` is exempt and has exactly two selected incidences. The
first supplier is also adjacent to the other exemption `z`. Reassign that
supplier to `z` and discard the second supplier. All ordinary receiver
counts are unchanged except possibly the other end of the discarded pair.
-/

namespace Erdos64ApexReroute

open Finset
open scoped Classical

variable {L R : Type*} [Fintype R]

noncomputable def incident (P : R → Finset L) (x : L) : Finset R :=
  univ.filter (fun r => x ∈ P r)

noncomputable def active (P : R → Finset L) : Finset R :=
  univ.filter (fun r => (P r).Nonempty)

/-- When the second exemption is a leaf, keep every supplier and move its
sole incident edge to the first exemption. -/
theorem one_incidence_reroute (N P : R → Finset L)
    (subset : ∀ r, P r ⊆ N r)
    (pair_size : ∀ r, (P r).Nonempty → (P r).card = 2)
    {z v w : L} {r : R} (zv : z ≠ v) (zw : z ≠ w) (vw : v ≠ w)
    (first : P r = {v,w}) (only : incident P v = {r}) (adj : z ∈ N r) :
    ∃ Q : R → Finset L,
      (∀ i, Q i ⊆ N i) ∧ (∀ i, (Q i).Nonempty → (Q i).card = 2) ∧
      incident Q v = ∅ ∧
      (incident Q z).card = (incident P z).card + 1 ∧
      (∀ x, x ≠ z → x ≠ v → incident Q x = incident P x) ∧
      active Q = active P := by
  classical
  let Q (i : R) := if i = r then {z,w} else P i
  have qr : Q r = {z,w} := by simp [Q]
  have other {i : R} (ir : i ≠ r) : Q i = P i := by simp [Q, ir]
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases ir : i = r
    · subst i
      rw [qr]
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact adj
      · have hw := mem_singleton.mp hx
        subst x
        apply subset r
        simp [first]
    · rw [other ir]
      exact subset i
  · intro i hi
    by_cases ir : i = r
    · subst i
      rw [qr, card_pair zw]
    · rw [other ir] at hi ⊢
      exact pair_size i hi
  · apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hv : v ∈ Q i := (mem_filter.mp hi).2
    by_cases ir : i = r
    · subst i
      simp [qr, zv.symm, vw] at hv
    · have old : i ∈ incident P v := mem_filter.mpr ⟨mem_univ _, other ir ▸ hv⟩
      simp [only, ir] at old
  · have dz : incident Q z = insert r (incident P z) := by
      ext i
      by_cases ir : i = r
      · subst i
        simp [incident, qr]
      · simp [incident, ir, other ir]
    have fresh : r ∉ incident P z := by simp [incident, first, zv, zw]
    rw [dz, card_insert_of_notMem fresh]
  · intro x xz xv
    ext i
    by_cases ir : i = r
    · subst i
      simp [incident, qr, first, xz, xv]
    · simp [incident, other ir]
  · ext i
    by_cases ir : i = r
    · subst i
      simp [active, qr, first]
    · simp [active, other ir]

theorem two_incidence_reroute (N P : R → Finset L)
    (subset : ∀ r, P r ⊆ N r)
    (pair_size : ∀ r, (P r).Nonempty → (P r).card = 2)
    {z v w t : L} {r s : R}
    (rs : r ≠ s) (zv : z ≠ v) (zw : z ≠ w) (vw : v ≠ w)
    (zt : z ≠ t) (vt : v ≠ t)
    (first : P r = {v,w}) (second : P s = {v,t})
    (both : incident P v = {r,s}) (adj : z ∈ N r) :
    ∃ Q : R → Finset L,
      (∀ i, Q i ⊆ N i) ∧ (∀ i, (Q i).Nonempty → (Q i).card = 2) ∧
      incident Q v = ∅ ∧
      (incident Q z).card = (incident P z).card + 1 ∧
      (incident Q t).card + 1 = (incident P t).card ∧
      (∀ x, x ≠ z → x ≠ v → x ≠ t → incident Q x = incident P x) ∧
      active Q = (active P).erase s := by
  classical
  let Q (i : R) := if i = r then {z,w} else if i = s then ∅ else P i
  have qr : Q r = {z,w} := by simp [Q]
  have qs : Q s = ∅ := by simp [Q, rs.symm]
  have other {i : R} (ir : i ≠ r) (is : i ≠ s) : Q i = P i := by simp [Q, ir, is]
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases ir : i = r
    · subst i
      rw [qr]
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact adj
      · have hw := mem_singleton.mp hx
        subst x
        apply subset r
        simp [first]
    · by_cases is : i = s
      · subst i
        simp [qs]
      · rw [other ir is]
        exact subset i
  · intro i hi
    by_cases ir : i = r
    · subst i
      rw [qr, card_pair zw]
    · by_cases is : i = s
      · subst i
        simp [qs] at hi
      · rw [other ir is] at hi ⊢
        exact pair_size i hi
  · apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hv : v ∈ Q i := (mem_filter.mp hi).2
    by_cases ir : i = r
    · subst i
      simp [qr, zv.symm, vw] at hv
    · by_cases is : i = s
      · subst i
        simp [qs] at hv
      · have old : i ∈ incident P v := mem_filter.mpr ⟨mem_univ _, other ir is ▸ hv⟩
        simp [both, ir, is] at old
  · have dz : incident Q z = insert r (incident P z) := by
      ext i
      by_cases ir : i = r
      · subst i
        simp [incident, qr]
      · by_cases is : i = s
        · subst i
          simp [incident, qs, second, rs.symm, zv, zt]
        · simp [incident, ir, other ir is]
    have fresh : r ∉ incident P z := by simp [incident, first, zv, zw]
    rw [dz, card_insert_of_notMem fresh]
  · have dt : incident Q t = (incident P t).erase s := by
      ext i
      by_cases ir : i = r
      · subst i
        simp [incident, qr, first, rs, zt.symm, vt.symm]
      · by_cases is : i = s
        · subst i
          simp [incident, qs]
        · simp [incident, other ir is, is]
    have present : s ∈ incident P t := by simp [incident, second]
    rw [dt, card_erase_add_one present]
  · intro x xz xv xt
    ext i
    by_cases ir : i = r
    · subst i
      simp [incident, qr, first, xz, xv]
    · by_cases is : i = s
      · subst i
        simp [incident, qs, second, xv, xt]
      · simp [incident, other ir is]
  · ext i
    by_cases ir : i = r
    · subst i
      simp [active, qr, first, rs]
    · by_cases is : i = s
      · subst i
        simp [active, qs]
      · simp [active, other ir is, is]

/-- With at most 31 suppliers, a distinguished cubic supplier that sees
both exemptions allows the projection to retain at most 30 active suppliers
or to keep at most one exemption. -/
private theorem thirty_or_one_defect_of_omitted (N P : R → Finset L)
    (subset : ∀ r, P r ⊆ N r)
    (pair_size : ∀ r, (P r).Nonempty → (P r).card = 2)
    (used : (active P).Nonempty) (cap : Fintype.card R ≤ 31)
    {z v w : L} {r : R} (zv : z ≠ v) (zw : z ≠ w) (vw : v ≠ w)
    (triple : N r = {z,v,w}) (omitted : z ∉ P r)
    (shield : ∀ i, v ∈ P i → z ∉ P i)
    (regular : ∀ x, x ≠ z → x ≠ v → (incident P x).card = 0 ∨ 3 ≤ (incident P x).card) :
    ∃ (Q : R → Finset L) (M : Finset L),
      (∀ i, Q i ⊆ N i) ∧ (∀ i, (Q i).Nonempty → (Q i).card = 2) ∧
      (active Q).Nonempty ∧ M.card ≤ 2 ∧
      (∀ x ∉ M, (incident Q x).card = 0 ∨ 3 ≤ (incident Q x).card) ∧
      ((active Q).card ≤ 30 ∨ M.card ≤ 1) := by
  classical
  by_cases small : (active P).card ≤ 30
  · refine ⟨P, {z,v}, subset, pair_size, used, by simp [zv], ?_, Or.inl small⟩
    intro x hx
    simp only [mem_insert, mem_singleton, not_or] at hx
    exact regular x hx.1 hx.2
  have all : active P = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ]
    omega
  have present : ∀ i, (P i).Nonempty := fun i =>
    (mem_filter.mp (show i ∈ active P by simp [all])).2
  have first : P r = {v,w} := by
    apply eq_of_subset_of_card_le
    · intro x hx
      have hx' := subset r hx
      rw [triple] at hx'
      exact (mem_insert.mp hx').resolve_left (fun e => omitted (e ▸ hx))
    · rw [card_pair vw, pair_size r (present r)]
  have vAtR : r ∈ incident P v := mem_filter.mpr ⟨mem_univ _, by simp [first]⟩
  have zAtR : z ∈ N r := by simp [triple]
  by_cases large : 3 ≤ (incident P v).card
  · refine ⟨P, {z}, subset, pair_size, used, by simp, ?_, by simp⟩
    intro x hx
    have xz : x ≠ z := by simpa using hx
    by_cases xv : x = v
    · exact Or.inr (xv ▸ large)
    · exact regular x xz xv
  have notEmpty := card_pos.mpr ⟨r, vAtR⟩
  by_cases one : (incident P v).card = 1
  · have only : incident P v = {r} := by
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr vAtR)
      simp [one]
    obtain ⟨Q, sub, shape, hv, _, other, active_eq⟩ :=
      one_incidence_reroute N P subset pair_size zv zw vw first only zAtR
    refine ⟨Q, {z}, sub, shape, active_eq.symm ▸ used, by simp, ?_, by simp⟩
    intro x hx
    have xz : x ≠ z := by simpa using hx
    by_cases xv : x = v
    · simp [xv, hv]
    · rw [other x xz xv]
      exact regular x xz xv
  have card2 : (incident P v).card = 2 := by omega
  obtain ⟨i, j, ij, eq⟩ := card_eq_two.mp card2
  obtain ⟨s, rs, both⟩ : ∃ s, r ≠ s ∧ incident P v = {r,s} := by
    have h := vAtR
    rw [eq, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · exact ⟨j, ij, eq⟩
    · exact ⟨i, ij.symm, eq.trans (pair_comm _ _)⟩
  have vAtS : v ∈ P s := (mem_filter.mp (show s ∈ incident P v by simp [both])).2
  have remains : ((P s).erase v).card = 1 := by
    rw [card_erase_of_mem vAtS, pair_size s (present s)]
  obtain ⟨t, ht⟩ := card_eq_one.mp remains
  have second : P s = {v,t} := by rw [← ht, insert_erase vAtS]
  have t_mem : t ∈ P s := by simp [second]
  have zt : z ≠ t := fun e => shield s vAtS (e.symm ▸ t_mem)
  have vt : v ≠ t := by
    have tm : t ∈ (P s).erase v := by simp [ht]
    exact (mem_erase.mp tm).1.symm
  obtain ⟨Q, sub, shape, hv, _, _, other, active_eq⟩ :=
    two_incidence_reroute N P subset pair_size rs zv zw vw zt vt first second both zAtR
  have count : (active Q).card + 1 = (active P).card := by
    rw [active_eq, card_erase_add_one (show s ∈ active P by simp [all])]
  have bound : (active P).card ≤ 31 := (card_le_univ _).trans cap
  refine ⟨Q, {z,t}, sub, shape, card_pos.mp (by omega), by simp [zt], ?_, Or.inl (by omega)⟩
  intro x hx
  simp only [mem_insert, mem_singleton, not_or] at hx
  by_cases xv : x = v
  · simp [xv, hv]
  · rw [other x hx.1 xv hx.2]
    exact regular x hx.1 xv

/-- The sharpened supplier budget takes exactly the no-shared-pair
condition supplied by the shielded selection. -/
theorem thirty_or_one_defect (N P : R → Finset L)
    (subset : ∀ r, P r ⊆ N r)
    (pair_size : ∀ r, (P r).Nonempty → (P r).card = 2)
    (used : (active P).Nonempty) (cap : Fintype.card R ≤ 31)
    {z v w : L} {r : R} (zv : z ≠ v) (zw : z ≠ w) (vw : v ≠ w)
    (triple : N r = {z,v,w})
    (shield : ∀ i, z ∈ P i → v ∉ P i)
    (regular : ∀ x, x ≠ z → x ≠ v → (incident P x).card = 0 ∨ 3 ≤ (incident P x).card) :
    ∃ (Q : R → Finset L) (M : Finset L),
      (∀ i, Q i ⊆ N i) ∧ (∀ i, (Q i).Nonempty → (Q i).card = 2) ∧
      (active Q).Nonempty ∧ M.card ≤ 2 ∧
      (∀ x ∉ M, (incident Q x).card = 0 ∨ 3 ≤ (incident Q x).card) ∧
      ((active Q).card ≤ 30 ∨ M.card ≤ 1) := by
  by_cases hz : z ∈ P r
  · rw [Finset.insert_comm] at triple
    exact thirty_or_one_defect_of_omitted N P subset pair_size used cap zv.symm vw zw
      triple (shield r hz) shield (fun x xv xz => regular x xz xv)
  · exact thirty_or_one_defect_of_omitted N P subset pair_size used cap zv zw vw
      triple hz (fun i hv hz => shield i hz hv) regular

end Erdos64ApexReroute

#print axioms Erdos64ApexReroute.one_incidence_reroute
#print axioms Erdos64ApexReroute.two_incidence_reroute
#print axioms Erdos64ApexReroute.thirty_or_one_defect
