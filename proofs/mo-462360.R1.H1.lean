import OMAReductions.R_mo_462360_R1

/-! The finite quadratic branch of Per Alexandersson's big-block problem.
The Bell log-concavity argument below is extracted from @sturdy4days's
`BellShape.bell_central` in reduction PR #126664. Credit: @edjez and @sturdy4days.

In the quadratic range put k=n-2j. The proof compares pairs of marked
block sizes term by term. The decreasing ratios of the normalized Bell
numbers let one centered inequality cover an entire interval of k values.
For small endpoints we certify the Bell numbers using finite Poisson
moments. For large endpoints we use the generating-function upper bound
and a single coloring count for the lower bound. All numerical witnesses
are checked by the kernel. The two exceptional small cases are evaluated
by their original finite sums. -/

namespace OMA.BigBlockQuadratic
open Finset
open OMA.R_mo_462360_R1

def b (n : ℕ) : ℚ := (n.bell:ℚ) / n.factorial

set_option maxHeartbeats 1250000 in
theorem bell_ratios : Antitone fun n => b (n+1)/b n := by
  let c (k : ℕ) : ℚ := ((k-1).factorial:ℚ)⁻¹
  let a (n i : ℕ) : ℚ := if i≤n then b (n-i) else 0

  have bell_pos (n : ℕ) : 0<n.bell := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.bell_succ]
      have h := Finset.single_le_sum (s:=Finset.Iic n)
        (f:=fun i => n.choose i*(n-i).bell) (fun i _ => Nat.zero_le _) (a:=0) (by simp)
      simp at h
      omega

  have b_pos (n : ℕ) : 0 < b n := by
    dsimp only [b]
    have := bell_pos n
    positivity

  have total_next (n : ℕ) :
      ∑ i ∈ range (n+1), c (i+1)*a n i = (n+1)*b (n+1) := by
    have fac : (n.factorial:ℚ)≠0 := by positivity
    apply (mul_left_inj' fac).mp
    rw [Finset.sum_mul]
    calc
      ∑ i ∈ range (n+1), c (i+1)*a n i*n.factorial =
          ∑ i ∈ range (n+1), (n.choose i:ℚ)*(n-i).bell := by
        apply sum_congr rfl
        intro i hi
        have le : i≤n := by simpa [Nat.lt_succ_iff] using mem_range.mp hi
        have eq : (n.choose i:ℚ)*i.factorial*(n-i).factorial=n.factorial := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
        simp only [a,if_pos le,b,c,Nat.add_sub_cancel]
        rw [←eq]
        field_simp
      _ = (n+1)*b (n+1)*n.factorial := by
        dsimp only [b]
        rw [Nat.bell_succ,←Nat.range_succ_eq_Iic,Nat.factorial_succ]
        push_cast
        field_simp

  have total (n : ℕ) :
      ∑ i ∈ range (n+1), c i*a n i = (n+1)*b n := by
    cases n with
    | zero => simp [a,b,c]
    | succ n =>
      rw [Finset.sum_range_succ']
      have eq : ∑ i ∈ range (n+1), c (i+1)*a (n+1) (i+1) =
          ∑ i ∈ range (n+1), c (i+1)*a n i := by simp [a]
      rw [eq,total_next]
      simp [a,c]
      ring

  have compare_sum (S : Finset ℕ) (c d u v : ℕ→ℚ)
      (h : ∀i∈S, ∀j∈S, 0 ≤ (d i*c j-c i*d j)*(u i*v j-v i*u j)) :
      (∑i∈S,c i*u i)*(∑i∈S,d i*v i) ≤ (∑i∈S,d i*u i)*(∑i∈S,c i*v i) := by
    have pos : 0 ≤ ∑i∈S,∑j∈S, (d i*c j-c i*d j)*(u i*v j-v i*u j) :=
      sum_nonneg fun i hi => sum_nonneg fun j hj => h i hi j hj
    have expand (i j : ℕ) :
        (d i*c j-c i*d j)*(u i*v j-v i*u j) =
          (d i*u i)*(c j*v j) - (c i*u i)*(d j*v j) +
          (c i*v i)*(d j*u j) - (d i*v i)*(c j*u j) := by ring
    simp only [expand,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul] at pos
    linarith only [pos]

  have c_order {i j : ℕ} (le : i≤j) : c i*c (j+1) ≤ c (i+1)*c j := by
    have pos (i : ℕ) : 0<c i := by dsimp only [c]; positivity
    have step (i : ℕ) : c (i+1) = c i / max (i:ℚ) 1 := by
      cases i with
      | zero => norm_num [c]
      | succ i =>
        rw [max_eq_left (by norm_cast; omega : (1:ℚ) ≤ ((i+1:ℕ):ℚ))]
        simp only [c,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
        rw [mul_inv_rev,div_eq_mul_inv]
    rw [step i,step j]
    have mn : max (i:ℚ) 1 ≤ max (j:ℚ) 1 := max_le_max_right 1 (by exact_mod_cast le)
    have pi : 0 < max (i:ℚ) 1 := lt_max_of_lt_right (by norm_num)
    have pj : 0 < max (j:ℚ) 1 := lt_max_of_lt_right (by norm_num)
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg (pos i).le (pos j).le) (sub_nonneg.mpr mn)]

  have a_order {n i j : ℕ} (le : i≤j)
      (ih : ∀m, m<n → b (m+2)/b (m+1) ≤ b (m+1)/b m) :
      a (n+1) i*a n j ≤ a n i*a (n+1) j := by
    by_cases hj : j≤n
    · have hi : i≤n := le.trans hj
      have ant (x y : ℕ) (xy : x≤y) (yn : y≤n) :
          b (y+1)/b y ≤ b (x+1)/b x := by
        induction y with
        | zero =>
          have eq : x=0 := by omega
          simp [eq]
        | succ y h =>
          by_cases eq : x=y+1
          · subst x; rfl
          · exact (ih y (by omega)).trans (h (by omega) (by omega))
      have comp := (div_le_div_iff₀ (b_pos _) (b_pos _)).mp
        (ant (n-j) (n-i) (by omega) (by omega))
      simp [a,hi,hj,show i≤n+1 by omega,show j≤n+1 by omega,
        show n+1-i=n-i+1 by omega,show n+1-j=n-j+1 by omega,mul_comm] at *
      exact comp
    · have nonneg (k l : ℕ) : 0≤a k l := by dsimp only [a]; split <;> simp [le_of_lt (b_pos _)]
      rw [show a n j=0 by simp [a,hj],mul_zero]
      exact mul_nonneg (nonneg _ _) (nonneg _ _)

  have ratio_step (n : ℕ) : b (n+2)/b (n+1) ≤ b (n+1)/b n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have term {i j : ℕ} (ij : i≤j) :
          0 ≤ (c (i+1)*c j-c i*c (j+1))*(a n i*a (n+1) j-a (n+1) i*a n j) :=
        mul_nonneg (sub_nonneg.mpr (c_order ij)) (sub_nonneg.mpr (a_order ij ih))
      have comp := compare_sum (range (n+2)) c (fun i => c (i+1)) (a n) (a (n+1)) (by
        intro i _ j _
        rcases le_total i j with pos|neg
        · exact term pos
        · nlinarith only [term neg])
      have prev (f : ℕ→ℚ) : ∑ i ∈ range (n+2), f i*a n i = ∑ i ∈ range (n+1), f i*a n i := by
        rw [sum_range_succ]
        simp [a]
      rw [prev c,prev (fun i=>c (i+1)),total n,total (n+1),total_next n,total_next (n+1)] at comp
      apply (div_le_div_iff₀ (b_pos _) (b_pos _)).mpr
      push_cast at comp
      have h : 0 < ((n:ℚ)+1)*((n:ℚ)+1+1) := by positivity
      apply (mul_le_mul_iff_right₀ h).mp
      nlinarith only [comp]

  have ratio_antitone : Antitone fun n => b (n+1)/b n :=
    antitone_nat_of_succ_le ratio_step

  exact ratio_antitone

private theorem bp (n : ℕ) : 0 < b n := by
  have h := BellLower.pow_le_factorial_mul_bell 1 n
  simp at h
  dsimp [b]
  positivity

private theorem shift (a c t : ℕ) (ac : a  ≤  c) :
    b (c+t) / b c  ≤  b (a+t) / b a := by
  induction t with
  | zero => simp [(bp _).ne']
  | succ t ih =>
    have step := bell_ratios (Nat.add_le_add_right ac t)
    calc
      _ = (b (c+t+1)/b (c+t)) * (b (c+t)/b c)  := by field_simp [(bp _).ne']; simp [Nat.add_assoc]
      _  ≤  (b (a+t+1)/b (a+t)) * (b (a+t)/b a) :=
        mul_le_mul step ih (div_nonneg (bp _).le (bp _).le) (div_nonneg (bp _).le (bp _).le)
      _ = _  := by field_simp [(bp _).ne']; simp [Nat.add_assoc]

/-- A centered gap inside [a,a+r+s] bounds both marked-block terms. -/
private theorem inside {a r s u d : ℕ} (left : a ≤ u) (right : u+2*d ≤ a+r+s)
    (dr : d ≤ r) (ds : d ≤ s) (gap : 2*b u*b (u+2*d)  ≤  b (u+d)^2) :
    2*b a*b (a+r+s)  ≤  b (a+r)*b (a+s) := by
  let z := a+r+s
  have zd : z-d+d=z := by dsimp [z]; omega
  have hleft := shift a u d left
  have hright := shift (u+d) (z-d) d (by dsimp [z]; omega)
  rw [zd,show u+d+d=u+2*d by omega] at hright
  have mid := (div_le_div_iff₀ (bp _) (bp _)).mp (shift (a+d) (a+s) (r-d) (by omega))
  rw [show a+s+(r-d)=z-d by dsimp [z]; omega,show a+d+(r-d)=a+r by omega] at mid
  have hg : (2:ℚ)  ≤  (b (u+d)/b u) * (b (u+d)/b (u+2*d)) := by
    rw [div_mul_div_comm,le_div_iff₀ (mul_pos (bp _) (bp _))]
    nlinarith only [gap]
  have hr : b (u+d)/b (u+2*d)  ≤  b (z-d)/b z :=
    (div_le_div_iff₀ (bp _) (bp _)).mpr (by linarith only [(div_le_div_iff₀ (bp _) (bp _)).mp hright])
  have hh := hg.trans (mul_le_mul hleft hr (div_nonneg (bp _).le (bp _).le) (div_nonneg (bp _).le (bp _).le))
  rw [div_mul_div_comm,le_div_iff₀ (mul_pos (bp _) (bp _))] at hh
  change 2*b a*b z  ≤  _
  nlinarith only [hh,mid]

/-- A finite Poisson moment with its denominator removed. -/
def H (n : ℕ) : ℕ → ℕ
  | 0 => 0^n
  | k+1 => (k+1)*H n k + (k+1)^n

private def S (k n : ℕ) : ℚ := ∑ h ∈ range (k+1), (h:ℚ)^n/h.factorial

private theorem sum_value (k n : ℕ) : S k n = (H n k : ℚ)/k.factorial := by
  induction k with
  | zero => simp [S,H]
  | succ k ih =>
    rw [show S (k+1) n = S k n + ((k+1:ℕ):ℚ)^n/(k+1).factorial by simp [S,sum_range_succ]]
    rw [ih,H,Nat.factorial_succ]
    push_cast
    field_simp

private theorem sum_mono {k l : ℕ} (le : k ≤ l) (n : ℕ) : S k n ≤ S l n := by
  apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega : k+1 ≤ l+1))
  intro i _ _
  positivity

private theorem sum_next (k n : ℕ) : S (k+1) (n+1) =
    ∑ i ∈ range (n+1), (n.choose i:ℚ)*S k i := by
  classical
  unfold S
  rw [sum_range_succ']
  simp only [Nat.cast_zero,zero_pow (Nat.succ_ne_zero n),zero_div,add_zero]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  have key := add_pow (h:ℚ) 1 n
  simp only [one_pow,mul_one] at key
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  calc
    _ = ((h:ℚ)+1)^n/h.factorial := by field_simp
    _ = _ := by rw [key,sum_div]; apply sum_congr rfl; intro i _; ring

private theorem bell_sandwich (n k : ℕ) :
    S k 0 * n.bell ≤ S (n+k) n ∧ S (n+k) n ≤ S (n+k) 0 * n.bell := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [show n+1+k=n+k+1 by omega,sum_next]
      have bellrec : (((n+1).bell:ℕ):ℚ) = ∑ i ∈ range (n+1), (n.choose i:ℚ)*i.bell := by
        exact_mod_cast (BigBlockMoments.bell_succ_choose n).symm
      rw [bellrec,mul_sum,mul_sum]
      constructor
      · apply sum_le_sum
        intro i hi
        have le : i ≤ n := by simpa [Nat.lt_succ_iff] using mem_range.mp hi
        have q := (ih i (by omega) k).1.trans (sum_mono (by omega : i+k ≤ n+k) i)
        calc
          _ = (n.choose i:ℚ)*(S k 0*i.bell) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left q (by positivity)
      · apply sum_le_sum
        intro i hi
        have le : i ≤ n := by simpa [Nat.lt_succ_iff] using mem_range.mp hi
        have q := (ih i (by omega) (n+k-i)).2
        rw [show i+(n+k-i)=n+k by omega] at q
        calc
          _ ≤ (n.choose i:ℚ)*(S (n+k+1) 0*i.bell) := by
            gcongr
            exact q.trans (mul_le_mul_of_nonneg_right (sum_mono (by omega) 0) (by positivity))
          _ = _ := by ring

private theorem norm_zero_upper (k : ℕ) : S k 0 ≤ 11/4 := by
  have hi := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num) (k+1)
  have hw : S k 0 = ∑ h ∈ range (k+1), (h.factorial:ℚ)⁻¹ := by simp [S]
  rw [hw]
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact (show (∑ h ∈ range (k+1), (h.factorial:ℝ)⁻¹) ≤ 11/4 by
    simpa using hi.trans (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 11/4))

private def D (n : ℕ) := (n+4).factorial*n.factorial

private theorem bounds_small (n : ℕ) :
    4*(H n (n+4):ℚ) ≤ 11*(D n:ℚ)*b n ∧ 27*(D n:ℚ)*b n ≤ 10*(H n (n+4):ℚ) := by
  have q := bell_sandwich n 4
  have low : (27:ℚ)/10 ≤ S 4 0 := by rw [sum_value]; decide +kernel
  have one := q.2.trans (mul_le_mul_of_nonneg_right (norm_zero_upper _) (Nat.cast_nonneg _))
  have two := (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg _)).trans q.1
  rw [sum_value] at one two
  have fa : (0:ℚ) < (n+4).factorial := by positivity
  dsimp [D,b]
  push_cast
  constructor
  · field_simp at one ⊢
    linarith only [one]
  · field_simp at two ⊢
    linarith only [two]

private theorem small_gap (u d : ℕ)
    (num : 24200*H u (u+4)*H (u+2*d) (u+2*d+4)*(D (u+d))^2 ≤
      11664*(H (u+d) (u+d+4))^2*D u*D (u+2*d)) :
    2*b u*b (u+2*d) ≤ b (u+d)^2 := by
  let z := u+2*d
  let m := u+d
  let h (i : ℕ) : ℚ := H i (i+4)
  let f (i : ℕ) : ℚ := D i
  have fpos (i : ℕ) : 0 < f i := by dsimp [f,D]; positivity
  have hi (i : ℕ) : b i ≤ 10*h i/(27*f i) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) (fpos i))).mpr
    linarith only [(bounds_small i).2]
  have lo (i : ℕ) : 4*h i/(11*f i) ≤ b i := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (fpos i))).mpr
    linarith only [(bounds_small i).1]
  have n : (24200:ℚ)*h u*h z*(f m)^2 ≤ 11664*(h m)^2*f u*f z := by dsimp [h,f,z,m]; exact_mod_cast num
  change 2*b u*b z ≤ b m ^ 2
  calc
    _ ≤ 2*(10*h u/(27*f u))*(10*h z/(27*f z)) := by gcongr <;> first | apply hi | exact (bp _).le
    _ ≤ (4*h m/(11*f m))^2 := by field_simp [(fpos _).ne', (fpos _).le, fpos]; nlinarith only [n]
    _ ≤ _ := by apply pow_le_pow_left₀ _ (lo m); dsimp [h]; positivity

/-- A rational Cauchy bound at radius p/128. The integer x certifies exp(p/128) ≤ x+1. -/
private theorem upper_at (n p x : ℕ) (hp : 0 < p)
    (radius : 87^p ≤ 32^p*(x+1)^128) :
    b n ≤ ((87^x*128^n:ℕ):ℚ)/(32^x*p^n:ℕ) := by
  let r : ℝ := (p:ℝ)/128
  have pos : 0 < r := by dsimp [r]; positivity
  have one : Real.exp 1 ≤ (87:ℝ)/32 := by linarith only [Real.exp_one_lt_d9]
  have en (k : ℕ) : Real.exp k ≤ ((87:ℝ)/32)^k := by
    rw [←Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le one k
  have rad : Real.exp r ≤ (x:ℝ)+1 := by
    apply (pow_le_pow_iff_left₀ (Real.exp_pos r).le (add_nonneg (Nat.cast_nonneg x) zero_le_one) (by decide : (128:ℕ) ≠ 0)).mp
    rw [←Real.exp_nat_mul,show ((128:ℕ):ℝ)*r=p by dsimp [r]; ring]
    apply (en p).trans
    rw [div_pow,div_le_iff₀ (pow_pos (by norm_num : (0:ℝ)<32) p)]
    rw [mul_comm]
    exact_mod_cast radius
  have expbound : Real.exp (Real.exp r-1) ≤ ((87:ℝ)/32)^x :=
    (Real.exp_le_exp.mpr (by linarith only [rad] : Real.exp r-1 ≤ x)).trans (en x)
  have up := (BellUpper.coefficient_le r pos.le n).trans expbound
  apply (Rat.cast_le (K := ℝ)).mp
  dsimp [b]
  push_cast
  have h := (le_div_iff₀ (pow_pos pos n)).mpr up
  convert h using 1
  dsimp [r]
  rw [div_pow,div_pow]
  field_simp

private theorem lower_at (n h : ℕ) :
    ((h^n:ℕ):ℚ)/(h.factorial*n.factorial:ℕ) ≤ b n := by
  dsimp [b]
  push_cast
  field_simp
  exact_mod_cast BellLower.pow_le_factorial_mul_bell h n

private theorem fraction_gap {A B C : ℚ} {a c f g s t : ℕ}
    (cpos : 0 ≤ C) (fp : 0 < f) (gp : 0 < g) (tp : 0 < t)
    (af : A ≤ (a:ℚ)/f) (cg : C ≤ (c:ℚ)/g) (st : (s:ℚ)/t ≤ B)
    (cert : 2*a*c*t^2 ≤ s^2*f*g) : 2*A*C ≤ B^2 := by
  have fpos : (0:ℚ) < f := by exact_mod_cast fp
  have gpos : (0:ℚ) < g := by exact_mod_cast gp
  have tpos : (0:ℚ) < t := by exact_mod_cast tp
  have eq : (2:ℚ)*a*c*(t:ℚ)^2 ≤ (s:ℚ)^2*f*g := by exact_mod_cast cert
  calc
    _ ≤ 2*((a:ℚ)/f)*((c:ℚ)/g) := by gcongr
    _ ≤ ((s:ℚ)/t)^2 := by field_simp [fpos,gpos,tpos]; nlinarith only [eq]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) st _

/-- In larger intervals one coefficient bound at each endpoint and a
single coloring term at the midpoint suffice. -/
private theorem large_gap (u d p x q y h : ℕ) (hp : 0 < p) (hq : 0 < q)
    (rx : 87^p ≤ 32^p*(x+1)^128) (ry : 87^q ≤ 32^q*(y+1)^128)
    (num : 2*(87^x*128^u)*(87^y*128^(u+2*d))*(h.factorial*(u+d).factorial)^2 ≤
      (h^(u+d))^2*(32^x*p^u)*(32^y*q^(u+2*d))) :
    2*b u*b (u+2*d) ≤ b (u+d)^2 := by
  apply fraction_gap (bp _).le _ _ _ (upper_at u p x hp rx)
    (upper_at (u+2*d) q y hq ry) (lower_at (u+d) h) num
  · exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 32)) (Nat.pow_pos hp)
  · exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 32)) (Nat.pow_pos hq)
  · exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

private theorem term {n r s : ℕ} (fits : r+s ≤ n)
    (comp : 2*b (n-r-s)*b n ≤ b (n-s)*b (n-r)) :
    2*n.bell*(n-r).choose s*(n-r-s).bell ≤ n.choose s*(n-r).bell*(n-s).bell := by
  have hs : s ≤ n := by omega
  have hrs : s ≤ n-r := by omega
  dsimp [b] at comp
  have goal : (2:ℚ)*n.bell*((n-r).choose s:ℕ)*(n-r-s).bell ≤
      (n.choose s:ℚ)*(n-r).bell*(n-s).bell := by
    rw [Nat.cast_choose ℚ hs,Nat.cast_choose ℚ hrs]
    field_simp at comp ⊢
    nlinarith only [comp]
  exact_mod_cast goal

private def Test (n j : ℕ) : Prop :=
  let one (m : ℕ) := ∑ r ∈ Icc j m, m.choose r*(m-r).bell
  2*n.bell*(∑ r ∈ Icc j n, n.choose r*one (n-r)) ≤ (one n)^2

private theorem test_of_gap {u d n j : ℕ} (room : 2*j ≤ n) (low : n-2*j ≤ u)
    (hi : u+2*d ≤ n) (small : d ≤ j) (gap : 2*b u*b (u+2*d) ≤ b (u+d)^2) : Test n j := by
  let w (m s : ℕ) := m.choose s*(m-s).bell
  let one (m : ℕ) := ∑ s ∈ Icc j m, w m s
  change 2*n.bell*(∑ r ∈ Icc j n, n.choose r*one (n-r)) ≤ (one n)^2
  have row (r : ℕ) (hr : r ∈ Icc j n) : 2*n.bell*one (n-r) ≤ (n-r).bell*one n := by
    have rr := mem_Icc.mp hr
    dsimp only [one]
    rw [mul_sum,mul_sum]
    apply le_trans (sum_le_sum (g:=fun s => (n-r).bell*w n s) ?_) (sum_le_sum_of_subset (Icc_subset_Icc_right (Nat.sub_le n r)))
    intro s hs
    have ss := mem_Icc.mp hs
    have fits : r+s ≤ n := by omega
    have comp := inside (a:=n-r-s) (r:=r) (s:=s) (u:=u) (d:=d) (by omega) (by omega) (by omega) (by omega) gap
    rw [show n-r-s+r+s=n by omega,show n-r-s+r=n-s by omega,show n-r-s+s=n-r by omega] at comp
    dsimp [w]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using term fits comp
  rw [sq]
  conv_rhs => lhs; change ∑ r ∈ Icc j n, w n r
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro r hr
  dsimp [w]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left (n.choose r) (row r hr)

set_option maxRecDepth 20000 in
private theorem interval_1 : 2*b 1*b (1+2*3) ≤ b (1+3)^2 :=
  small_gap 1 3 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_2 : 2*b 2*b (2+2*4) ≤ b (2+4)^2 :=
  small_gap 2 4 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_3 : 2*b 3*b (3+2*4) ≤ b (3+4)^2 :=
  small_gap 3 4 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_4 : 2*b 4*b (4+2*5) ≤ b (4+5)^2 :=
  small_gap 4 5 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_5 : 2*b 5*b (5+2*6) ≤ b (5+6)^2 :=
  small_gap 5 6 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_7 : 2*b 7*b (7+2*6) ≤ b (7+6)^2 :=
  small_gap 7 6 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_9 : 2*b 9*b (9+2*8) ≤ b (9+8)^2 :=
  small_gap 9 8 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_11 : 2*b 11*b (11+2*10) ≤ b (11+10)^2 :=
  small_gap 11 10 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_14 : 2*b 14*b (14+2*12) ≤ b (14+12)^2 :=
  small_gap 14 12 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_17 : 2*b 17*b (17+2*15) ≤ b (17+15)^2 :=
  small_gap 17 15 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_21 : 2*b 21*b (21+2*17) ≤ b (21+17)^2 :=
  small_gap 21 17 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_25 : 2*b 25*b (25+2*21) ≤ b (25+21)^2 :=
  small_gap 25 21 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_30 : 2*b 30*b (30+2*25) ≤ b (30+25)^2 :=
  small_gap 30 25 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_36 : 2*b 36*b (36+2*29) ≤ b (36+29)^2 :=
  small_gap 36 29 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_43 : 2*b 43*b (43+2*35) ≤ b (43+35)^2 :=
  small_gap 43 35 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_51 : 2*b 51*b (51+2*41) ≤ b (51+41)^2 :=
  small_gap 51 41 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_60 : 2*b 60*b (60+2*49) ≤ b (60+49)^2 :=
  small_gap 60 49 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_71 : 2*b 71*b (71+2*57) ≤ b (71+57)^2 :=
  small_gap 71 57 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_84 : 2*b 84*b (84+2*67) ≤ b (84+67)^2 :=
  small_gap 84 67 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_99 : 2*b 99*b (99+2*79) ≤ b (99+79)^2 :=
  small_gap 99 79 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_116 : 2*b 116*b (116+2*93) ≤ b (116+93)^2 :=
  small_gap 116 93 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_136 : 2*b 136*b (136+2*108) ≤ b (136+108)^2 :=
  small_gap 136 108 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_159 : 2*b 159*b (159+2*127) ≤ b (159+127)^2 :=
  small_gap 159 127 (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_186 : 2*b 186*b (186+2*148) ≤ b (186+148)^2 :=
  large_gap 186 148 498 48 598 106 77 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_218 : 2*b 218*b (218+2*172) ≤ b (218+172)^2 :=
  large_gap 218 172 508 52 605 112 87 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_255 : 2*b 255*b (255+2*202) ≤ b (255+202)^2 :=
  large_gap 255 202 526 60 636 143 99 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_298 : 2*b 298*b (298+2*236) ≤ b (298+236)^2 :=
  large_gap 298 236 540 67 642 150 113 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_348 : 2*b 348*b (348+2*275) ≤ b (348+275)^2 :=
  large_gap 348 275 559 78 658 170 128 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_407 : 2*b 407*b (407+2*321) ≤ b (407+321)^2 :=
  large_gap 407 321 573 87 678 199 146 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_476 : 2*b 476*b (476+2*375) ≤ b (476+375)^2 :=
  large_gap 476 375 593 102 697 231 166 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_556 : 2*b 556*b (556+2*438) ≤ b (556+438)^2 :=
  large_gap 556 438 605 112 715 266 189 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_649 : 2*b 649*b (649+2*512) ≤ b (649+512)^2 :=
  large_gap 649 512 636 143 726 290 216 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_758 : 2*b 758*b (758+2*597) ≤ b (758+597)^2 :=
  large_gap 758 597 642 150 744 334 246 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_885 : 2*b 885*b (885+2*697) ≤ b (885+697)^2 :=
  large_gap 885 697 658 170 760 379 281 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_1033 : 2*b 1033*b (1033+2*813) ≤ b (1033+813)^2 :=
  large_gap 1033 813 678 199 776 429 320 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_1206 : 2*b 1206*b (1206+2*949) ≤ b (1206+949)^2 :=
  large_gap 1206 949 689 217 793 490 365 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_1408 : 2*b 1408*b (1408+2*1107) ≤ b (1408+1107)^2 :=
  large_gap 1408 1107 704 244 810 560 417 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_1643 : 2*b 1643*b (1643+2*1293) ≤ b (1643+1293)^2 :=
  large_gap 1643 1293 726 290 832 665 476 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_1918 : 2*b 1918*b (1918+2*1508) ≤ b (1918+1508)^2 :=
  large_gap 1918 1508 739 321 846 742 544 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_2238 : 2*b 2238*b (2238+2*1760) ≤ b (2238+1760)^2 :=
  large_gap 2238 1760 754 361 865 861 621 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_2612 : 2*b 2612*b (2612+2*2053) ≤ b (2612+2053)^2 :=
  large_gap 2612 2053 776 429 880 968 710 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_3048 : 2*b 3048*b (3048+2*2396) ≤ b (3048+2396)^2 :=
  large_gap 3048 2396 793 490 899 1123 812 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_3557 : 2*b 3557*b (3557+2*2796) ≤ b (3557+2796)^2 :=
  large_gap 3557 2796 810 560 915 1273 929 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_4151 : 2*b 4151*b (4151+2*3262) ≤ b (4151+3262)^2 :=
  large_gap 4151 3262 830 655 932 1454 1064 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_4844 : 2*b 4844*b (4844+2*3807) ≤ b (4844+3807)^2 :=
  large_gap 4844 3807 846 742 952 1700 1218 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_5652 : 2*b 5652*b (5652+2*4442) ≤ b (5652+4442)^2 :=
  large_gap 5652 4442 862 841 969 1942 1394 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem interval_5806 : 2*b 5806*b (5806+2*5577) ≤ b (5806+5577)^2 :=
  large_gap 5806 5577 865 861 985 2200 1550 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem quadratic : OMA.R_mo_462360_R1.H1 := by
  intro n j hj hjmax hn hnmax
  change Test n j
  by_cases ex1 : n=5 ∧ j=2
  · obtain ⟨rfl,rfl⟩ := ex1
    unfold Test
    decide +kernel
  by_cases ex2 : n=8 ∧ j=3
  · obtain ⟨rfl,rfl⟩ := ex2
    unfold Test
    decide +kernel
  let k := n-2*j
  have kr : n=k+2*j := by dsimp [k]; omega
  have kpos : 1 ≤ k := by omega
  have kj : k < j := by omega
  have kmax : k ≤ 5806 := by omega
  by_cases h1 : k ≤ 1
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_1
  by_cases h2 : k ≤ 2
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_2
  by_cases h3 : k ≤ 3
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_3
  by_cases h4 : k ≤ 4
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_4
  by_cases h5 : k ≤ 5
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_5
  by_cases h7 : k ≤ 7
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_7
  by_cases h9 : k ≤ 9
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_9
  by_cases h11 : k ≤ 11
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_11
  by_cases h14 : k ≤ 14
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_14
  by_cases h17 : k ≤ 17
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_17
  by_cases h21 : k ≤ 21
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_21
  by_cases h25 : k ≤ 25
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_25
  by_cases h30 : k ≤ 30
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_30
  by_cases h36 : k ≤ 36
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_36
  by_cases h43 : k ≤ 43
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_43
  by_cases h51 : k ≤ 51
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_51
  by_cases h60 : k ≤ 60
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_60
  by_cases h71 : k ≤ 71
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_71
  by_cases h84 : k ≤ 84
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_84
  by_cases h99 : k ≤ 99
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_99
  by_cases h116 : k ≤ 116
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_116
  by_cases h136 : k ≤ 136
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_136
  by_cases h159 : k ≤ 159
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_159
  by_cases h186 : k ≤ 186
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_186
  by_cases h218 : k ≤ 218
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_218
  by_cases h255 : k ≤ 255
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_255
  by_cases h298 : k ≤ 298
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_298
  by_cases h348 : k ≤ 348
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_348
  by_cases h407 : k ≤ 407
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_407
  by_cases h476 : k ≤ 476
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_476
  by_cases h556 : k ≤ 556
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_556
  by_cases h649 : k ≤ 649
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_649
  by_cases h758 : k ≤ 758
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_758
  by_cases h885 : k ≤ 885
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_885
  by_cases h1033 : k ≤ 1033
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_1033
  by_cases h1206 : k ≤ 1206
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_1206
  by_cases h1408 : k ≤ 1408
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_1408
  by_cases h1643 : k ≤ 1643
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_1643
  by_cases h1918 : k ≤ 1918
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_1918
  by_cases h2238 : k ≤ 2238
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_2238
  by_cases h2612 : k ≤ 2612
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_2612
  by_cases h3048 : k ≤ 3048
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_3048
  by_cases h3557 : k ≤ 3557
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_3557
  by_cases h4151 : k ≤ 4151
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_4151
  by_cases h4844 : k ≤ 4844
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_4844
  by_cases h5652 : k ≤ 5652
  · exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_5652
  exact test_of_gap (by omega) (by omega) (by omega) (by omega) interval_5806

end OMA.BigBlockQuadratic

theorem OMA.solution : OMA.R_mo_462360_R1.H1 := OMA.BigBlockQuadratic.quadratic
