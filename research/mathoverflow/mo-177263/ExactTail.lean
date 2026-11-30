import OMAStatements.S_mo_177263

/-!
Exact scaling of the large-time return tail. The two private lemmas below,
`approx` and `period_return`, are reproduced from dzako's proof in
https://github.com/lefttosolve2/open-math-agents/pull/159719 .
The registered definitions and statement are also due to dzako.
The dilation argument and exact tail identity are by @edjez.
-/
namespace OMA.ParticleReturnExact
open OMA.S_mo_177263 Set MeasureTheory
open scoped ENNReal BigOperators

/-- Pigeonhole on the simultaneous fractional parts of the first Q^n+1 multiples. -/
private theorem approx {n Q : ℕ} (hQ : 0<Q) (x : Fin n → ℝ) :
    ∃ k : ℕ, 0<k ∧ k≤Q^n ∧ ∀ i, ∃ m : ℤ, |(k:ℝ)*x i-m| ≤ 1/(Q:ℝ) := by
  classical
  have qpos : 0 < (Q:ℝ) := by exact_mod_cast hQ
  let part (t : ℕ) (i : Fin n) := Int.fract ((t:ℝ)*x i)
  let bin (t : Fin (Q^n+1)) (i : Fin n) : Fin Q :=
    ⟨⌊(Q:ℝ)*part t i⌋₊, (Nat.floor_lt (mul_nonneg qpos.le (Int.fract_nonneg _)) ).mpr
      (by nlinarith [mul_lt_mul_of_pos_left (Int.fract_lt_one ((t:ℝ)*x i)) qpos])⟩
  have hc : Fintype.card (Fin n → Fin Q) < Fintype.card (Fin (Q^n+1)) := by simp
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hc
  have ordered (u v : Fin (Q^n+1)) (huv : u < v) (he : bin u=bin v) :
      ∃ k : ℕ, 0<k ∧ k≤Q^n ∧ ∀ i, ∃ m : ℤ, |(k:ℝ)*x i-m| ≤ 1/(Q:ℝ) := by
    refine ⟨v.val-u.val,Nat.sub_pos_of_lt huv,by have := v.isLt; omega,?_⟩
    intro i
    have hf : ⌊(Q:ℝ)*part u i⌋₊ = ⌊(Q:ℝ)*part v i⌋₊ := congrArg Fin.val (congrFun he i)
    have l₁ := Nat.floor_le (mul_nonneg qpos.le (Int.fract_nonneg ((u:ℝ)*x i)))
    have l₂ := Nat.floor_le (mul_nonneg qpos.le (Int.fract_nonneg ((v:ℝ)*x i)))
    have r₁ := Nat.lt_floor_add_one ((Q:ℝ)*part u i)
    have r₂ := Nat.lt_floor_add_one ((Q:ℝ)*part v i)
    change ((⌊(Q:ℝ)*part u i⌋₊ : ℕ):ℝ) ≤ _ at l₁
    change ((⌊(Q:ℝ)*part v i⌋₊ : ℕ):ℝ) ≤ _ at l₂
    rw [hf] at l₁ r₁
    refine ⟨⌊(v:ℝ)*x i⌋-⌊(u:ℝ)*x i⌋,?_⟩
    rw [Nat.cast_sub (by exact le_of_lt huv), Int.cast_sub]
    have dif : ((v:ℝ)-(u:ℝ))*x i - ((⌊(v:ℝ)*x i⌋:ℝ)-(⌊(u:ℝ)*x i⌋:ℝ)) =
        part v i - part u i := by unfold part Int.fract; ring
    rw [dif,abs_le]
    constructor
    · rw [← neg_div,div_le_iff₀ qpos]
      change _ ≤ (part v i - part u i)*(Q:ℝ)
      dsimp [part] at *
      nlinarith
    · rw [le_div_iff₀ qpos]
      dsimp [part] at *
      nlinarith
  rcases lt_or_gt_of_ne ne with h|h
  · exact ordered a b h eq
  · exact ordered b a h eq.symm

/-- At a multiple of one particle's period, approximate the other n phases. -/
private theorem period_return {n Q : ℕ} (hQ : 0<Q) (v : Speeds (n+1)) (j : Fin (n+1))
    (hj : 0<v j) :
    Returned v (1/(Q:ℝ)) ((Q:ℝ)^n / v j) := by
  obtain ⟨k,hk,hb,h⟩ := approx hQ (fun i : Fin n => v (j.succAbove i) / v j)
  choose m hm using h
  let z : Fin (n+1) → ℤ := j.succAboveCases k m
  refine ⟨(k:ℝ)/v j,⟨by positivity,div_le_div_of_nonneg_right (by exact_mod_cast hb) hj.le⟩,z,?_,?_⟩
  · intro e
    have ep := congrFun e j
    simp [z] at ep
    omega
  · intro i
    refine j.succAboveCases ?_ (fun i => ?_) i
    · simp [z,div_mul_cancel₀ _ hj.ne']
    · simpa [z,div_mul_eq_mul_div,mul_div_assoc,mul_comm,mul_left_comm,mul_assoc,div_eq_mul_inv] using hm i


open scoped Pointwise

/-- Accelerating all velocities by r and dividing time by r leaves every encounter unchanged. -/
theorem returned_smul_iff {d : ℕ} (v : Speeds d) {r δ T : ℝ} (hr : 0 < r) :
    Returned (r • v) δ (T/r) ↔ Returned v δ T := by
  constructor
  · rintro ⟨s, hs, m, hm, hit⟩
    refine ⟨s*r, ⟨mul_nonneg hs.1 hr.le, (le_div_iff₀ hr).mp hs.2⟩, m, hm, ?_⟩
    intro i
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hit i
  · rintro ⟨s, hs, m, hm, hit⟩
    refine ⟨s/r, ⟨div_nonneg hs.1 hr.le, div_le_div_of_nonneg_right hs.2 hr.le⟩, m, hm, ?_⟩
    intro i
    simpa only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hr.ne'] using hit i

/-- At large times every survivor is confined to a smaller cube. -/
private theorem confined {n Q : ℕ} (hQ : 0 < Q) {r T : ℝ} (hr : 0 < r)
    (hT : (Q : ℝ)^n ≤ T) (v : Speeds (n+1))
    (missing : ¬ Returned v (1/(Q:ℝ)) (T/r)) (i : Fin (n+1)) : v i ≤ r := by
  by_contra! hi
  have vi : 0 < v i := hr.trans hi
  have tq : 0 < (Q : ℝ)^n := by positivity
  have bound : (Q : ℝ)^n / v i ≤ T/r := by
    calc
      _ ≤ (Q : ℝ)^n / r := div_le_div_of_nonneg_left tq.le hr hi.le
      _ ≤ _ := div_le_div_of_nonneg_right hT hr.le
  obtain ⟨s, hs, m, hm, hit⟩ := period_return hQ v i vi
  exact missing ⟨s, ⟨hs.1, hs.2.trans bound⟩, m, hm, hit⟩

/-- Exact homogeneity of the survival tail beyond the period-return threshold. -/
theorem tail_scale {n Q : ℕ} (hQ : 0 < Q) {r T : ℝ} (hr : 0 < r)
    (hr₁ : r ≤ 1) (hT : (Q : ℝ)^n ≤ T) :
    tail (n+1) (1/(Q:ℝ)) (T/r) =
      ENNReal.ofReal (r^(n+1)) * tail (n+1) (1/(Q:ℝ)) T := by
  let S (t : ℝ) := cube (n+1) \ {v | Returned v (1/(Q:ℝ)) t}
  have sets : S (T/r) = r • S T := by
    ext v
    constructor
    · rintro ⟨hc, hn⟩
      let w : Speeds (n+1) := fun i => v i / r
      have hw : r • w = v := by
        funext i
        change r * (v i / r) = v i
        field_simp
      refine ⟨w, ⟨⟨fun i => div_nonneg (hc.1 i) hr.le, fun i => ?_⟩, ?_⟩, hw⟩
      · change v i / r ≤ 1
        exact (div_le_one hr).mpr (confined hQ hr hT v hn i)
      · intro hit
        apply hn
        rw [← hw]
        exact (returned_smul_iff w hr).mpr hit
    · rintro ⟨w, ⟨hc, hn⟩, rfl⟩
      refine ⟨⟨fun i => mul_nonneg hr.le (hc.1 i), fun i => ?_⟩, ?_⟩
      · change r * w i ≤ 1
        exact (mul_le_mul_of_nonneg_left (hc.2 i) hr.le).trans (by simpa using hr₁)
      · exact fun h => hn ((returned_smul_iff w hr).mp h)
  change volume (S (T/r)) = _ * volume (S T)
  rw [sets, Measure.addHaar_smul_of_nonneg volume hr.le]
  simp [Speeds]

/-- The tail at any large time is its value at the threshold times a power. -/
theorem tail_eq_power {n Q : ℕ} (hQ : 0 < Q) {T : ℝ} (hT : (Q : ℝ)^n ≤ T) :
    tail (n+1) (1/(Q:ℝ)) T =
      ENNReal.ofReal (((Q:ℝ)^n/T)^(n+1)) * tail (n+1) (1/(Q:ℝ)) ((Q:ℝ)^n) := by
  have hK : 0 < (Q : ℝ)^n := by positivity
  have ht : 0 < T := hK.trans_le hT
  have h := tail_scale hQ (div_pos hK ht) ((div_le_one ht).mpr hT) (le_refl ((Q:ℝ)^n))
  rwa [show (Q:ℝ)^n / ((Q:ℝ)^n/T) = T by field_simp] at h

end OMA.ParticleReturnExact

#print axioms OMA.ParticleReturnExact.tail_eq_power
#print axioms OMA.ParticleReturnExact.tail_scale
