import OMAStatements.S_mo_175804
import Mathlib

-- Credit: @edjez
/-! The six-degree extension is obtained by summing over active pairs. At a
single active index, invariance forces four distinct monic quadratic factors. -/

open MvPolynomial hiding R
open OMA.S_mo_175804

namespace ProjectionProof

private noncomputable def keep (t : Finset (Fin 4)) : Poly →ₐ[ℝ] Poly :=
  aeval (fun v => match v with
    | .inl i => if i ∈ t then X (.inl i) else 0
    | .inr j => X (.inr j))

private theorem keep_D (t : Finset (Fin 4)) (i : Fin 4) :
    keep t (D i) = if i ∈ t then D i else 0 := by simp [keep, D]

private theorem keep_S (t : Finset (Fin 4)) (i : Fin 4) : keep t (S i) = S i := by simp [keep, S]

private theorem keep_R (t : Finset (Fin 4)) : keep t R = R := by simp [keep, R]

private theorem project_eq : project = keep {0, 1} := by
  apply MvPolynomial.algHom_ext
  intro v
  rcases v with i | z
  · fin_cases i <;> simp [project, keep]
  · simp [project, keep]

private theorem cov_S (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    rename (permVar σ) (S i) = S (σ i) := by simp [S, permVar]

private theorem cov_D (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    rename (permVar σ) (D i) = D (σ i) := by simp [D, permVar]

private theorem cov_sumS (σ : Equiv.Perm (Fin 4)) :
    rename (permVar σ) (∑ i, S i) = ∑ i, S i := by
  simp only [map_sum, cov_S]
  exact Equiv.sum_comp σ S

private theorem cov_pair (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    rename (permVar σ) (pairQuartic i j) = pairQuartic (σ i) (σ j) := by
  have hr : rename (permVar σ) R = R := by simp [R, permVar]
  simp only [pairQuartic, aTerm, bTerm, cTerm, map_add, map_sub, map_mul, map_pow, map_ofNat,
    cov_D, cov_S, hr, cov_sumS]

private theorem symmetric_particular : Invariant particular := by
  intro σ
  let term (i j : Fin 4) : Poly := if i = j then 0 else D i * D j * pairQuartic i j
  have equivariant (i j : Fin 4) : rename (permVar σ) (term i j) = term (σ i) (σ j) := by
    by_cases h : i = j <;> simp [term, h, cov_D, cov_pair]
  change rename (permVar σ) (C _ * ∑ i, ∑ j, term i j) = C _ * ∑ i, ∑ j, term i j
  simp only [map_mul, rename_C, map_sum, equivariant]
  congr 1
  calc
    _ = ∑ i, ∑ j, term (σ i) j := Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (term (σ i))
    _ = ∑ i, ∑ j, term i j := Equiv.sum_comp σ (fun i => ∑ j, term i j)

private theorem pair_comm (i j : Fin 4) : pairQuartic j i = pairQuartic i j := by
  have ha : aTerm j i = aTerm i j := by unfold aTerm; ring
  unfold pairQuartic
  rw [ha]
  ring

private theorem projected_particular : project particular = D 0 * D 1 * pairQuartic 0 1 := by
  classical
  rw [project_eq]
  have hp : keep {0,1} (pairQuartic 0 1) = pairQuartic 0 1 := by
    simp [pairQuartic, aTerm, bTerm, cTerm, keep_D, keep_S, keep_R, map_ofNat]
  have hp' : keep {0,1} (pairQuartic 1 0) = pairQuartic 0 1 := by rw [pair_comm 0 1, hp]
  simp [particular, Fin.sum_univ_four, keep_D, hp, hp', MvPolynomial.algHom_C]
  have half : (C (2 : ℝ)⁻¹ : Poly) * 2 = 1 := by
    calc
      _ = C ((2 : ℝ)⁻¹ * 2) := by rw [map_mul, map_ofNat]
      _ = 1 := by norm_num
  linear_combination (D 0 * D 1 * pairQuartic 0 1) * half

private theorem hom_pair (i j : Fin 4) : (pairQuartic i j).IsHomogeneous 4 := by
  have hd (k : Fin 4) : (D k).IsHomogeneous 1 := isHomogeneous_X _ _
  have hs (k : Fin 4) : (S k).IsHomogeneous 1 := isHomogeneous_X _ _
  have hr : R.IsHomogeneous 1 := isHomogeneous_X _ _
  have hsum : (∑ k, S k).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun k _ => hs k)
  have twice (p : Poly) {n} (h : p.IsHomogeneous n) : (2 * p).IsHomogeneous n := by
    rw [two_mul]; exact h.add h
  have hc : cTerm.IsHomogeneous 1 := hr.sub hsum
  have hb (k) : (bTerm k).IsHomogeneous 1 := (hr.add hsum).sub (twice _ (hs k))
  have ha : (aTerm i j).IsHomogeneous 1 := (hc.add (twice _ (hs i))).add (twice _ (hs j))
  have hi : (D i ^ 2).IsHomogeneous 2 := (hd i).pow 2
  have hj : (D j ^ 2).IsHomogeneous 2 := (hd j).pow 2
  exact (((hi.sub (ha.mul (hb j))).mul (hi.sub (hc.mul (hb i)))).add
    ((hj.sub (hc.mul (hb j))).mul (hj.sub (ha.mul (hb i)))) |>.add
    ((twice _ hi).mul hj)).sub (((ha.mul (hb j)).mul hc).mul (hb i))

private theorem hom_particular : particular.IsHomogeneous 6 := by
  unfold particular
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.sum; intro i _
  apply IsHomogeneous.sum; intro j _
  split
  · exact isHomogeneous_zero ..
  · exact (((isHomogeneous_X ℝ (.inl i : Var)).mul (isHomogeneous_X ℝ (.inl j : Var))).mul
      (hom_pair i j))

private abbrev F := FractionRing Poly
private noncomputable def intoF : Poly →+* F := algebraMap Poly F
private theorem intoF_inj : Function.Injective intoF := IsFractionRing.injective Poly F

/-- Leave one difference as the univariate indeterminate, and all the
coefficient parameters as independent indeterminates in the coefficient ring. -/
private noncomputable def axis (i : Fin 4) : Poly →ₐ[ℝ] Polynomial Poly :=
  aeval (fun v => match v with
    | .inl j => if j = i then Polynomial.X else 0
    | .inr k => Polynomial.C (X (.inr k)))

private noncomputable def axisF (i : Fin 4) : Poly →+* Polynomial F :=
  (Polynomial.mapRingHom intoF).comp (axis i).toRingHom

private theorem axis_degree (i : Fin 4) (p : Poly) : (axisF i p).natDegree ≤ p.totalDegree := by
  change ((axis i p).map intoF).natDegree ≤ p.totalDegree
  apply Polynomial.natDegree_map_le.trans
  conv_lhs => rw [p.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [axis, aeval_monomial]
  apply (Polynomial.natDegree_mul_le ..).trans
  change (Polynomial.C (C (coeff m p))).natDegree + _ ≤ _
  rw [Polynomial.natDegree_C, zero_add, Finsupp.prod]
  apply (Polynomial.natDegree_prod_le ..).trans
  apply le_trans _ (le_totalDegree hm)
  apply Finset.sum_le_sum
  intro v _
  rcases v with j | k
  · by_cases h : j = i <;> simp [h]
  · simp

private theorem axis_eval (i : Fin 4) (p : Poly) :
    (axis i p).eval (D i) = keep {i} p := by
  let E : Polynomial Poly →ₐ[ℝ] Poly :=
    (Polynomial.aeval (R := Poly) (D i)).restrictScalars ℝ
  have he : E.comp (axis i) = keep {i} := by
    apply MvPolynomial.algHom_ext
    intro v
    rcases v with j | z
    · by_cases h : j = i <;> simp [E, axis, keep, h, D]
    · simp [E, axis, keep]
  exact DFunLike.congr_fun he p

private theorem axisF_zero {i : Fin 4} {p : Poly} (h : axisF i p = 0) : keep {i} p = 0 := by
  have hz : axis i p = 0 := Polynomial.map_injective intoF intoF_inj (by simpa [axisF] using h)
  rw [← axis_eval, hz, Polynomial.eval_zero]

private noncomputable def rootParam (i j : Fin 4) : Poly :=
  if j = i then cTerm * bTerm i else aTerm i j * bTerm j

private noncomputable def factor (i j : Fin 4) : Polynomial F :=
  Polynomial.X ^ 2 - Polynomial.C (intoF (rootParam i j))

/-- One concrete simultaneous evaluation distinguishes all four parameters
for each possible active index. -/
private def sampleS : Fin 4 → ℤ := ![1,2,4,8]

private def sampleRoot (i j : Fin 4) : ℤ :=
  if j = i then 15 * (45 - 2 * sampleS i)
  else (15 + 2 * sampleS i + 2 * sampleS j) * (45 - 2 * sampleS j)

private theorem params_distinct (i : Fin 4) : Function.Injective (rootParam i) := by
  let value : Var → ℝ := Sum.elim (fun _ => 0) (Option.elim · 30 (fun j => (sampleS j : ℝ)))
  have hs : (∑ k, (sampleS k : ℝ)) = 15 := by
    rw [Fin.sum_univ_four]
    change ((1 : ℤ) : ℝ) + 2 + 4 + 8 = 15
    norm_num
  have ev (j) : MvPolynomial.eval value (rootParam i j) = (sampleRoot i j : ℝ) := by
    by_cases he : j = i <;>
      simp [rootParam, sampleRoot, he, aTerm, bTerm, cTerm, S, R, value, hs] <;> ring
  have found : ∀ u v w, sampleRoot u v = sampleRoot u w → v = w := by decide
  intro j k h
  have he := congrArg (MvPolynomial.eval value) h
  rw [ev, ev] at he
  exact found i j k (by exact_mod_cast he)

private theorem factors_coprime (i : Fin 4) {j k : Fin 4} (h : j ≠ k) :
    IsCoprime (factor i j) (factor i k) := by
  have hne : intoF (rootParam i k) - intoF (rootParam i j) ≠ 0 :=
    sub_ne_zero.mpr (fun he => h ((params_distinct i (intoF_inj he)).symm))
  let a := intoF (rootParam i j)
  let b := intoF (rootParam i k)
  refine ⟨Polynomial.C ((b-a)⁻¹), -Polynomial.C ((b-a)⁻¹), ?_⟩
  change Polynomial.C ((b-a)⁻¹) * (Polynomial.X ^ 2 - Polynomial.C a) +
    (-Polynomial.C ((b-a)⁻¹)) * (Polynomial.X^2 - Polynomial.C b) = 1
  calc
    _ = Polynomial.C ((b-a)⁻¹) * (Polynomial.C b - Polynomial.C a) := by ring
    _ = 1 := by rw [← Polynomial.C_sub, ← Polynomial.C_mul, inv_mul_cancel₀ hne, map_one]

private theorem axisF_D (i j : Fin 4) : axisF i (D j) = if j = i then Polynomial.X else 0 := by
  by_cases h : j = i <;> simp [axisF, axis, D, h]

private theorem axisF_S (i j : Fin 4) : axisF i (S j) = Polynomial.C (intoF (S j)) := by
  simp [axisF, axis, S]

private theorem axisF_R (i : Fin 4) : axisF i R = Polynomial.C (intoF R) := by
  simp [axisF, axis, R]

private theorem axis_factorization {i j : Fin 4} (hij : i ≠ j) :
    axisF i (pairQuartic i j) = factor i j * factor i i := by
  simp only [pairQuartic, aTerm, bTerm, cTerm, factor, rootParam, hij.symm, if_false, if_true,
    map_add, map_sub, map_mul, map_pow, map_ofNat, map_sum, axisF_D, axisF_S, axisF_R]
  ring

private theorem axis_project_rename (σ : Equiv.Perm (Fin 4)) (p : Poly) :
    axis (σ 0) (rename (permVar σ) (project p)) = axis (σ 0) (rename (permVar σ) p) := by
  let a := (axis (σ 0)).comp (rename (permVar σ))
  suffices he : a.comp project = a from DFunLike.congr_fun he p
  apply MvPolynomial.algHom_ext
  intro v
  rcases v with j | z
  · by_cases h : j.val ≤ 1
    · simp [a, project, h]
    · have hj : j ≠ 0 := by intro he; subst j; simp at h
      simp [a, project, axis, h, hj, permVar]
  · simp [a, project]

private theorem perm_pair (i j : Fin 4) (hne : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
  let τ := Equiv.swap 0 i
  have ht : τ 0 = i := Equiv.swap_apply_left ..
  have hn : τ 1 ≠ i := by rw [← ht]; exact τ.injective.ne (by decide)
  refine ⟨τ.trans (Equiv.swap (τ 1) j), ?_, ?_⟩
  · change Equiv.swap (τ 1) j (τ 0) = i
    rw [ht, Equiv.swap_apply_of_ne_of_ne hn.symm hne]
  · exact Equiv.swap_apply_left ..

private theorem axis_pair_dvd {p : Poly} (hp : Invariant p) (hd : pairQuartic 0 1 ∣ project p)
    {i j : Fin 4} (hne : i ≠ j) : factor i j * factor i i ∣ axisF i p := by
  obtain ⟨σ, h0, h1⟩ := perm_pair i j hne
  have h := map_dvd (axisF i) (map_dvd (rename (permVar σ)) hd)
  rw [cov_pair, h0, h1, axis_factorization hne] at h
  have he := axis_project_rename σ p
  rw [h0, hp σ] at he
  change factor i j * factor i i ∣ (axis i p).map intoF
  rw [← he]
  exact h

private theorem axis_vanishes {p : Poly} (hp : Invariant p) (hd : pairQuartic 0 1 ∣ project p)
    (hdeg : p.totalDegree ≤ 6) (i : Fin 4) : keep {i} p = 0 := by
  apply axisF_zero
  by_contra hn
  have hall (j : Fin 4) : factor i j ∣ axisF i p := by
    by_cases h : i = j
    · subst j
      obtain ⟨k, hk⟩ := exists_ne i
      exact dvd_of_mul_left_dvd (axis_pair_dvd hp hd hk.symm)
    · exact dvd_of_mul_right_dvd (axis_pair_dvd hp hd h)
  have hprod := Fintype.prod_dvd_of_coprime (fun j k h => factors_coprime i h) hall
  have hbig := Polynomial.natDegree_le_of_dvd hprod hn
  have hmon (j : Fin 4) : (factor i j).Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => hmon j)] at hbig
  simp only [factor, Polynomial.natDegree_X_pow_sub_C, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hbig
  have hsmall := (axis_degree i p).trans hdeg
  omega

private abbrev Fits (t : Finset (Fin 4)) (m : Var →₀ ℕ) : Prop :=
  ∀ i, 0 < m (.inl i) → i ∈ t

private theorem keep_monomial (t : Finset (Fin 4)) (m : Var →₀ ℕ) (a : ℝ) :
    keep t (monomial m a) = if Fits t m then monomial m a else 0 := by
  classical
  by_cases h : Fits t m
  · rw [if_pos h, keep, aeval_monomial, monomial_eq, MvPolynomial.algebraMap_eq, Finsupp.prod,
      Finsupp.prod]
    congr 1
    apply Finset.prod_congr rfl
    intro v hv
    rcases v with j | z
    · simp [h j (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))]
    · rfl
  · rw [if_neg h, keep, aeval_monomial, Finsupp.prod]
    simp only [Fits, not_forall] at h
    obtain ⟨j, hj, hmiss⟩ := h
    rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj.ne'), mul_zero]
    simp [hmiss, zero_pow hj.ne']

private theorem coeff_keep (t : Finset (Fin 4)) (p : Poly) (m : Var →₀ ℕ) :
    (keep t p).coeff m = if Fits t m then p.coeff m else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [keep_monomial]
    by_cases he : u = m
    · subst u
      by_cases h : Fits t m
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, coeff_zero]
    · rw [coeff_monomial, if_neg he]
      by_cases hu : Fits t u
      · rw [if_pos hu, coeff_monomial, if_neg he]
        simp
      · rw [if_neg hu, coeff_zero]
        simp
  | add p q hp hq =>
    rw [map_add, coeff_add, hp, hq, coeff_add]
    by_cases h : Fits t m
    · simp only [if_pos h]
    · simp only [if_neg h, add_zero]

private theorem kernel_iff {k : Poly} (hk : Invariant k) : project k = 0 ↔ ThreeIndexTerms k := by
  classical
  rw [project_eq]
  constructor
  · intro hz m hm
    by_contra! few
    let t := Finset.univ.filter fun i : Fin 4 => 0 < m (.inl i)
    change t.card < 3 at few
    have bound : t.card ≤ 2 := by omega
    have cover : ∀ s : Finset (Fin 4), s.card ≤ 2 → ∃ σ : Equiv.Perm (Fin 4),
        ∀ i ∈ s, σ i ∈ ({0,1} : Finset (Fin 4)) := by decide
    obtain ⟨σ, hσ⟩ := cover t bound
    let e : Var ≃ Var := σ.sumCongr σ.optionCongr
    have he : (⇑e) = permVar σ := rfl
    have hfit : Fits {0,1} (m.mapDomain e) := by
      intro j hj
      obtain ⟨b, rfl⟩ := σ.surjective j
      apply hσ b
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change 0 < m.mapDomain e (e (.inl b)) at hj
      rwa [Finsupp.mapDomain_apply e.injective] at hj
    have hc := congrArg (MvPolynomial.coeff (m.mapDomain e)) hz
    rw [coeff_keep, if_pos hfit, coeff_zero, ← hk σ, ← he, coeff_rename_mapDomain _ e.injective] at hc
    exact (mem_support_iff.mp hm) hc
  · intro hs
    ext m
    rw [coeff_keep, coeff_zero]
    split_ifs with hm
    · by_contra hnon
      have h3 := hs m (mem_support_iff.mpr hnon)
      have hsub : (Finset.univ.filter fun i : Fin 4 => 0 < m (.inl i)) ⊆ {0,1} :=
        fun a ha => hm a (Finset.mem_filter.mp ha).2
      have hc := Finset.card_le_card hsub
      norm_num at hc
      omega
    · rfl

private theorem keep_comp (s t : Finset (Fin 4)) (h : s ⊆ t) (p : Poly) :
    keep s (keep t p) = keep s p := by
  suffices he : (keep s).comp (keep t) = keep s from DFunLike.congr_fun he p
  apply MvPolynomial.algHom_ext
  intro v
  rcases v with j | k
  · change keep s (keep t (D j)) = keep s (D j)
    by_cases hj : j ∈ t
    · simp [keep_D, hj]
    · have hjs : j ∉ s := fun hs => hj (h hs)
      simp [keep_D, hj, hjs]
  · simp [keep]

private noncomputable def dropVar (i : Fin 4) : Poly →ₐ[ℝ] Poly :=
  aeval (fun v => if v = .inl i then 0 else X v)

private theorem dvd_sub_drop (i : Fin 4) (p : Poly) : D i ∣ p - dropVar i p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [dropVar]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j ih =>
    rw [map_mul, show dropVar i (X j) = (if j = .inl i then 0 else X j) by simp [dropVar]]
    by_cases h : j = .inl i
    · subst j; simp [D]
    · rw [if_neg h, ← sub_mul]
      exact dvd_mul_of_dvd_left ih _

private theorem drop_project {i j : Fin 4} (h : ({i,j} : Finset (Fin 4)) = {0,1}) (hne : i ≠ j)
    (p : Poly) : dropVar i (project p) = keep {j} p := by
  rw [project_eq, ← h]
  clear h
  suffices he : (dropVar i).comp (keep {i,j}) = keep {j} from DFunLike.congr_fun he p
  apply MvPolynomial.algHom_ext
  intro v
  rcases v with b | z
  · by_cases hb : b = i <;> by_cases hc : b = j <;> simp_all [keep, dropVar]
  · simp [keep, dropVar]

private theorem unchanged_Q : project (pairQuartic 0 1) = pairQuartic 0 1 := by
  rw [project_eq]
  simp [pairQuartic, aTerm, bTerm, cTerm, keep_D, keep_S, keep_R, map_ofNat]

private theorem nonzero_one_axis {i : Fin 4} (h : i = 0 ∨ i = 1) :
    keep {i} (pairQuartic 0 1) ≠ 0 := by
  let val : Var → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
  intro hz
  have he := congrArg (MvPolynomial.eval val) hz
  rcases h with rfl | rfl <;>
    norm_num [pairQuartic, aTerm, bTerm, cTerm, keep, D, S, R, val, map_ofNat] at he

private theorem Q_ne : pairQuartic 0 1 ≠ 0 := fun h =>
  nonzero_one_axis (i := 0) (Or.inl rfl) (by rw [h, map_zero])

private theorem projected_multiple {n : ℕ} {p : Poly} (h : Admissible n p) (hn : n ≤ 6) :
    ∃ u : Poly, project p = D 0 * D 1 * pairQuartic 0 1 * u := by
  obtain ⟨t, ht⟩ := h.2.2.2
  have hproj : project p = pairQuartic 0 1 * project t := by
    have hp := congrArg project ht
    rw [map_mul, unchanged_Q, project_eq, keep_comp _ _ (Finset.Subset.refl _) p] at hp
    simpa only [project_eq] using hp
  have zeroAt {i : Fin 4} (hi : i = 0 ∨ i = 1) : keep {i} t = 0 := by
    have haxis := axis_vanishes h.2.1 h.2.2.2 (h.1.totalDegree_le.trans hn) i
    have hs : ({i} : Finset (Fin 4)) ⊆ {0,1} := by rcases hi with rfl | rfl <;> decide
    have he := congrArg (keep {i}) ht
    rw [project_eq, keep_comp _ _ hs, haxis, map_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (nonzero_one_axis hi)
  have d0 : D 0 ∣ project t := by
    have h0 := dvd_sub_drop 0 (project t)
    rwa [drop_project (j := 1) rfl (by decide), zeroAt (Or.inr rfl), sub_zero] at h0
  have d1 : D 1 ∣ project t := by
    have h1 := dvd_sub_drop 1 (project t)
    rwa [drop_project (j := 0) (by decide) (by decide), zeroAt (Or.inl rfl), sub_zero] at h1
  obtain ⟨v, hv⟩ := d0
  rw [hv] at d1
  have hvdiv : D 1 ∣ v := (MvPolynomial.X_dvd_mul_iff.mp d1).resolve_left
    (fun bad => (by decide : (Sum.inl (1 : Fin 4) : Var) ≠ .inl 0) (MvPolynomial.X_dvd_X.mp bad))
  obtain ⟨u, hu⟩ := hvdiv
  exact ⟨u, by rw [hproj, hv, hu]; ring⟩

private theorem hom_project {n : ℕ} {p : Poly} (h : p.IsHomogeneous n) :
    (project p).IsHomogeneous n := by
  unfold project
  rw [← one_mul n]
  apply h.aeval (n := 1)
  intro v
  cases v with
  | inl i => dsimp; split <;> first | apply isHomogeneous_X | apply isHomogeneous_zero
  | inr j => exact isHomogeneous_X _ _

private theorem particular_proj_ne : D 0 * D 1 * pairQuartic 0 1 ≠ 0 :=
  mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) Q_ne

private theorem particular_admissible : Admissible 6 particular := by
  refine ⟨hom_particular, symmetric_particular, ?_, ?_⟩ <;> rw [projected_particular]
  · exact particular_proj_ne
  · exact dvd_mul_left _ _

private theorem sharp {n : ℕ} {p : Poly} (h : Admissible n p) (hn : n ≤ 6) :
    n = 6 ∧ ∃ a : ℝ, a ≠ 0 ∧ project p = C a * project particular := by
  obtain ⟨u, hu⟩ := projected_multiple h hn
  have hne := h.2.2.1
  have hun : u ≠ 0 := by intro e; exact hne (by rw [hu, e, mul_zero])
  have hbase : (D 0 * D 1 * pairQuartic 0 1).IsHomogeneous 6 :=
    ((isHomogeneous_X ℝ (.inl 0 : Var)).mul (isHomogeneous_X ℝ (.inl 1 : Var))).mul (hom_pair 0 1)
  have degree := (hom_project h.1).totalDegree hne
  rw [hu, totalDegree_mul_of_isDomain particular_proj_ne hun, hbase.totalDegree particular_proj_ne] at degree
  have hconstant := totalDegree_eq_zero_iff_eq_C.mp (show u.totalDegree = 0 by omega)
  refine ⟨by omega, u.coeff 0, ?_, ?_⟩
  · intro hz
    apply hun
    simpa only [hz, map_zero] using hconstant
  · rw [hu, projected_particular]
    conv_lhs => rw [hconstant]
    ring

private theorem classification (p : Poly) : Admissible 6 p ↔
    ∃ (a : ℝ) (k : Poly), a ≠ 0 ∧ k.IsHomogeneous 6 ∧ Invariant k ∧
      ThreeIndexTerms k ∧ p = C a * particular + k := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := (sharp h le_rfl).2
    let k := p - C a * particular
    have hInv : Invariant k := fun σ => by
      simp [k, h.2.1 σ, symmetric_particular σ]
    have hk0 : project k = 0 := by
      simp [k, MvPolynomial.algHom_C, he]
    exact ⟨a, k, ha, h.1.sub (hom_particular.C_mul a), hInv, (kernel_iff hInv).mp hk0, by dsimp [k]; ring⟩
  · rintro ⟨a, k, ha, hk, hi, ht, rfl⟩
    have hk0 := (kernel_iff hi).mpr ht
    have he : project (C a * particular + k) = C a * project particular := by
      simp [MvPolynomial.algHom_C, hk0]
    refine ⟨(hom_particular.C_mul a).add hk, fun σ => by simp [hi σ, symmetric_particular σ], ?_, ?_⟩
    · rw [he, projected_particular]
      exact mul_ne_zero (C_ne_zero.mpr ha) particular_proj_ne
    · rw [he]
      exact dvd_mul_of_dvd_right particular_admissible.2.2.2 _

end ProjectionProof

open ProjectionProof in
theorem OMA.solution : type_of% @OMA.S_mo_175804.main := by
  refine ⟨⟨⟨particular, particular_admissible⟩, ?_⟩, classification⟩
  rintro n ⟨p, hp⟩
  by_contra! hn
  have := (sharp hp hn.le).1
  omega
