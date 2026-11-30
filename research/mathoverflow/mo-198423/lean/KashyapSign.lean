import KashyapHahn
import KashyapSampling

/-! The sign of a product of three Hahn polynomials on the balanced slice. -/
namespace Kashyap.Sign
open Polynomial Finset Sampling Hahn

/-- The sign prescribed by a total degree. -/
def Signed (n : ℕ) (x : ℚ) : Prop :=
  (n % 4 = 0 → 0 ≤ x) ∧ (n % 4 = 2 → x ≤ 0) ∧ (n % 2 = 1 → x = 0)

private theorem signed_zero (n : ℕ) : Signed n 0 := by simp [Signed]
private theorem signed_add {n x y} (hx : Signed n x) (hy : Signed n y) : Signed n (x+y) := by
  exact ⟨fun h => add_nonneg (hx.1 h) (hy.1 h),fun h => add_nonpos (hx.2.1 h) (hy.2.1 h),
    fun h => by rw [hx.2.2 h,hy.2.2 h,add_zero]⟩
private theorem signed_scale {n t x} (ht : 0 ≤ t) (hx : Signed n x) : Signed n (t*x) := by
  exact ⟨fun h => mul_nonneg ht (hx.1 h),fun h => mul_nonpos_of_nonneg_of_nonpos ht (hx.2.1 h),
    fun h => by rw [hx.2.2 h,mul_zero]⟩
private theorem signed_flip {n d x} (hd : d = n+2) (hx : Signed n x) : Signed d (-x) := by
  exact ⟨fun h => neg_nonneg.mpr (hx.2.1 (by omega)),fun h => neg_nonpos.mpr (hx.1 (by omega)),
    fun h => by rw [hx.2.2 (by omega),neg_zero]⟩
private theorem signed_period {n d x} (hd : d = n+4) (hx : Signed n x) : Signed d x := by
  exact ⟨fun h => hx.1 (by omega),fun h => hx.2.1 (by omega),fun h => hx.2.2 (by omega)⟩

noncomputable def block (m a i : ℕ) : ℚ[X] := W a (fun x => H i m a x)
noncomputable def V (m a b c i j k : ℕ) : ℚ :=
  (block m a i * block m b j * block m c k).coeff m

private theorem W_scale (a : ℕ) (t : ℚ) (f : ℕ → ℚ) :
    W a (fun x => t*f x) = C t * W a f := by
  ext x
  simp [mul_left_comm]

private noncomputable def partner (m a b c i j k : ℕ) : ℚ :=
  (b:ℚ)*(block m a i * W (b-1) (fun x => H j (m+1:ℕ) b (x+1:ℕ) - H j (m+1:ℕ) b x) *
    block (m+1) c k).coeff m

private theorem recurrence (m a b c i j k : ℕ) (hc : a+1+b+c=2*(m+1)) :
    V (m+1) (a+1) b c (i+1) j k =
      -((a:ℚ)+1)*(partner m a b c i j k + partner m a c b i k j) := by
  let sizes : Bool → ℕ := fun s => if s then c else b
  let f : Bool → ℕ → ℚ := fun s x => if s then H k (m+1:ℕ) c x else H j (m+1:ℕ) b x
  let q : ℕ → ℚ := fun x => H i m a x
  have eq : (fun x : ℕ => H (i+1) (m+1:ℕ) (a+1:ℕ) x) = Sampling.raise (m+1) (a+1) q := by
    funext x
    cases x <;> simp [Sampling.raise,H,Hahn.raise,q]
  have r := balanced_recurrence m a sizes q f (by simpa [sizes,add_assoc,add_left_comm,add_comm] using hc)
  have er : ({true,false} : Finset Bool).erase false = {true} := by decide
  simp [sizes,f,Fintype.univ_bool,er] at r
  unfold V block
  rw [eq]
  unfold partner block
  dsimp only [q] at *
  simp only [Nat.cast_add_one,neg_add_rev] 
  convert r using 1 <;> ac_rfl

private theorem block_connection (m c k : ℕ) (hk : k ≤ m) :
    block (m+1) c k = C (top k (m+1:ℕ))*block m c k - C (lower k (m+1:ℕ) c)*block m c (k-2) := by
  ext x
  have e := connection k (m+1:ℕ) c (by exact_mod_cast (show k < m+1 by omega)) x
  simp only [Nat.cast_add_one,add_sub_cancel_right] at e
  simp only [block,coeff_W,coeff_sub,coeff_C_mul,Nat.cast_add_one]
  rw [e]
  ring

private theorem partner_succ (m a b c i j k : ℕ) (hk : k ≤ m) :
    partner m a (b+1) c i (j+1) k =
      ((b:ℚ)+1)*((j:ℚ)+1)*(2*((m:ℚ)+1)-j) *
        (top k (m+1:ℕ)*V m a b c i j k - lower k (m+1:ℕ) c*V m a b c i j (k-2)) := by
  have diff : (fun x : ℕ => H (j+1) (m+1:ℕ) (b+1:ℕ) (x+1:ℕ) - H (j+1) (m+1:ℕ) (b+1:ℕ) x) =
      fun x : ℕ => (((j:ℚ)+1)*(2*((m:ℚ)+1)-j))*H j m b x := by
    funext x
    simpa using difference j (m+1:ℕ) (b+1:ℕ) x
  unfold partner
  rw [diff, W_scale,block_connection m c k hk]
  simp only [Nat.add_sub_cancel,Nat.cast_add_one]
  change _ * (block m a i * (C _ * block m b j) * _).coeff m = _
  have distribute (A B D E : ℚ[X]) (t u v : ℚ) :
      A * (C t * B) * (C u * D - C v * E) =
        C t * (C u * (A*B*D) - C v * (A*B*E)) := by ring
  rw [distribute]
  simp only [coeff_C_mul,coeff_sub,V]
  ring

private def Statement (m : ℕ) : Prop :=
  ∀ (a b c i j k : ℕ), a+b+c=2*m → i ≤ a → j ≤ b → k ≤ c → i ≤ m → j ≤ m → k ≤ m →
    Signed (i+j+k) (V m a b c i j k)

private theorem signed_partner {m a b c i j k : ℕ} (ih : Statement m)
    (cap : a+1+b+c=2*(m+1)) (hia : i ≤ a) (hjb : j ≤ b) (hkc : k ≤ c)
    (him : i ≤ m) (hjm : j ≤ m+1) (hki : k ≤ i+1) :
    Signed (i+1+j+k) (-(partner m a b c i j k)) := by
  cases j with
  | zero => simpa [partner,H,W] using signed_zero (i+1+0+k)
  | succ j =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    have hk : k ≤ m := by omega
    have ik := ih a b c i j k (by omega) hia (by omega) hkc him (by omega) hk
    have ik' := ih a b c i j (k-2) (by omega) hia (by omega) (by omega) him (by omega) (by omega)
    have hkm : (k:ℚ) < (m+1:ℕ) := by exact_mod_cast (show k < m+1 by omega)
    have ht := (top_pos (Nat.cast_nonneg (α:=ℚ) k) hkm).le
    have hl := lower_nonneg (show (k:ℚ) ≤ (c:ℚ) by exact_mod_cast hkc) hkm
    have hs : Signed (i+1+(j+1)+k) (lower k (m+1:ℕ) c * V m a b c i j (k-2)) := by
      by_cases h : 2 ≤ k
      · exact signed_scale hl (signed_period (by omega) ik')
      · obtain rfl|rfl : k=0 ∨ k=1 := by omega
        all_goals simpa [lower] using signed_zero _
    have negtop := signed_scale ht (signed_flip (d:=i+1+(j+1)+k) (by omega) ik)
    rw [partner_succ _ _ _ _ _ _ _ hk]
    rw [show -( ((b:ℚ)+1)*((j:ℚ)+1)*(2*((m:ℚ)+1)-j)*
        (top k (m+1:ℕ)*V m a b c i j k - lower k (m+1:ℕ) c*V m a b c i j (k-2))) =
        (((b:ℚ)+1)*((j:ℚ)+1)*(2*((m:ℚ)+1)-j))*
        (top k (m+1:ℕ)*(-V m a b c i j k) + lower k (m+1:ℕ) c*V m a b c i j (k-2)) by ring]
    apply signed_scale _ (signed_add negtop hs)
    have : (j:ℚ) ≤ (m:ℚ) := by exact_mod_cast (show j ≤ m by omega)
    exact mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α:=ℚ) m])

private theorem V_const (m a b c : ℕ) : Signed 0 (V m a b c 0 0 0) := by
  refine ⟨fun _ => ?_,fun h => by omega,fun h => by omega⟩
  unfold V
  have mul_nn (p q : ℚ[X]) (hp : ∀ n,0 ≤ p.coeff n) (hq : ∀ n,0 ≤ q.coeff n) :
      ∀ n,0 ≤ (p*q).coeff n := fun n => by
    rw [coeff_mul]
    exact sum_nonneg fun t _ => mul_nonneg (hp _) (hq _)
  have h (s n : ℕ) : 0 ≤ (block m s 0).coeff n := by simp [block,H]
  exact mul_nn _ _ (mul_nn _ _ (h a) (h b)) (h c) m

private theorem first_largest {m : ℕ} (ih : Statement m) {a b c i j k : ℕ}
    (cap : a+b+c=2*(m+1)) (hia : i ≤ a) (hjb : j ≤ b) (hkc : k ≤ c)
    (him : i ≤ m+1) (hji : j ≤ i) (hki : k ≤ i) : Signed (i+j+k) (V (m+1) a b c i j k) := by
  cases i with
  | zero =>
    obtain rfl : j=0 := by omega
    obtain rfl : k=0 := by omega
    exact V_const ..
  | succ i =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
    have x := signed_partner ih cap (by omega) hjb hkc (by omega) (by omega) hki
    have y := signed_partner (a:=a) (b:=c) (c:=b) (i:=i) (j:=k) (k:=j) ih
      (by omega) (by omega) hkc hjb (by omega) (by omega) hji
    rw [show i+1+k+j=i+1+j+k by omega] at y
    rw [recurrence _ _ _ _ _ _ _ cap,show -((a:ℚ)+1)*(partner m a b c i j k+partner m a c b i k j)=
      ((a:ℚ)+1)*(-partner m a b c i j k + -partner m a c b i k j) by ring]
    exact signed_scale (by positivity) (signed_add x y)

/-- Joint Hahn moments have the sign determined by the total degree modulo four.
Capacity-zero blocks include the cases with fewer than three blocks. -/
theorem vertex_sign (m a b c i j k : ℕ) (cap : a+b+c=2*m) (hia : i ≤ a) (hjb : j ≤ b)
    (hkc : k ≤ c) (him : i ≤ m) (hjm : j ≤ m) (hkm : k ≤ m) : Signed (i+j+k) (V m a b c i j k) := by
  suffices h : ∀ n, Statement n from h m a b c i j k cap hia hjb hkc him hjm hkm
  intro n
  induction n with
  | zero =>
    intro a b c i j k _ _ _ _ h₁ h₂ h₃
    obtain rfl : i=0 := by omega
    obtain rfl : j=0 := by omega
    obtain rfl : k=0 := by omega
    exact V_const ..
  | succ n ih =>
    intro a b c i j k hca ha hb hc hi hj hk
    by_cases h : j ≤ i ∧ k ≤ i
    · exact first_largest ih hca ha hb hc hi h.1 h.2
    by_cases g : k ≤ j
    · have z := first_largest (a:=b) (b:=a) (c:=c) ih (by omega) hb ha hc hj (by omega) g
      simpa [V,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using z
    · have z := first_largest (a:=c) (b:=a) (c:=b) ih (by omega) hc ha hb hk (by omega) (by omega)
      simpa [V,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using z

end Kashyap.Sign
