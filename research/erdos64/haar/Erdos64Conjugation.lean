import Erdos64Haar
import Erdos64Rectangle
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-! A single relation between two matching maps forces a short cycle. -/

namespace Erdos64Conjugation

open SimpleGraph Erdos64Haar

variable {I W : Type*}

/-- If three pointwise distinct matchings satisfy `U (V (V x)) = V (U x)` at one
point, every graph containing those matchings contains a 4- or 8-cycle. -/
theorem ofLocalRelation {G : SimpleGraph W} (U V : I → I)
    (hV : Function.Injective V) (hidU : ∀ i, i ≠ U i) (hidV : ∀ i, i ≠ V i)
    (hUV : ∀ i, U i ≠ V i) (left right : I → W)
    (hl : Function.Injective left) (hr : Function.Injective right)
    (hd : ∀ i j, left i ≠ right j)
    (edgeId : ∀ i, G.Adj (left i) (right i))
    (edgeU : ∀ i, G.Adj (left i) (right (U i)))
    (edgeV : ∀ i, G.Adj (left i) (right (V i))) (x : I)
    (h : U (V (V x)) = V (U x)) :
    ∃ (w : W) (c : G.Walk w w), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  by_cases hx : V (V x) = x
  · have hchain : List.IsChain G.Adj
        [left x, right (V x), left (V x), right x, left x] := by
      simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
      exact ⟨edgeV x, (edgeId _).symm, (by simpa only [hx] using edgeV (V x)), (edgeId _).symm⟩
    have hn : [left x, right (V x), left (V x), right x].Nodup := by
      simp [List.nodup_cons, hd, Ne.symm (hd _ _), hl.ne (hidV x), hr.ne (hidV x).symm]
    obtain ⟨c, hc, hlen⟩ := cycleOfChain (left x) [right (V x), left (V x), right x]
      hchain (by simp) hn
    exact ⟨left x, c, hc, Or.inl hlen⟩
  · have hux : U x ≠ V (V x) := by
      intro e
      exact hUV (U x) (by rwa [← e] at h)
    have hchain : List.IsChain G.Adj
        [left x, right (U x), left (U x), right (V (U x)),
          left (V (V x)), right (V (V x)), left (V x), right (V x), left x] := by
      simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
      exact ⟨edgeU x, (edgeId _).symm, edgeV _, h ▸ (edgeU (V (V x))).symm,
        edgeId _, (edgeV _).symm, edgeId _, (edgeV _).symm⟩
    have hn : [left x, right (U x), left (U x), right (V (U x)),
          left (V (V x)), right (V (V x)), left (V x), right (V x)].Nodup := by
      simp [List.nodup_cons, hd, Ne.symm (hd _ _), hl.ne (hidU x),
        hl.ne (Ne.symm hx), hl.ne (hidV x), hr.ne (hidV (U x)), hr.ne hux,
        hr.ne (hUV x), hl.ne hux, hl.ne (hUV x), hr.ne (hV.ne (hUV x)),
        hr.ne (hV.ne (hidU x).symm), hl.ne (hidV (V x)).symm,
        hr.ne (hidV (V x)).symm]
    obtain ⟨c, hc, hlen⟩ := cycleOfChain (left x)
      [right (U x), left (U x), right (V (U x)), left (V (V x)),
        right (V (V x)), left (V x), right (V x)] hchain (by simp) hn
    exact ⟨left x, c, hc, Or.inr hlen⟩

private theorem patchVertex_injective (left right : I → W)
    (hl : Function.Injective left) (hr : Function.Injective right)
    (hd : ∀ i j, left i ≠ right j) : Function.Injective (patchVertex left right) := by
  rintro ⟨(_ | _), i⟩ ⟨(_ | _), j⟩ h
  · cases hl h
    rfl
  · exact (hd _ _ h).elim
  · exact (hd _ _ h.symm).elim
  · cases hr h
    rfl

private theorem cycle_of_patch {G : SimpleGraph W} (left right : I → W)
    (hl : Function.Injective left) (hr : Function.Injective right) (hd : ∀ i j, left i ≠ right j)
    (r : I → I → Prop) (edge : ∀ i j, r i j → G.Adj (left i) (right j))
    (x : Bool × I) (xs : List (Bool × I)) (n : ℕ)
    (hchain : List.IsChain (patchAdj r) (x :: (xs ++ [x])))
    (hlen : (x :: xs).length = n) (hmin : 3 ≤ n) (hn : (x :: xs).Nodup) :
    ∃ (w : W) (c : G.Walk w w), c.IsCycle ∧ c.length = n := by
  obtain ⟨c, hc, hlen'⟩ := patchCycle left right r edge x xs hchain (hlen ▸ hmin)
    (hn.map (patchVertex_injective left right hl hr hd))
  exact ⟨_, c, hc, hlen'.trans hlen⟩

/-- The incidences of the two-rail patch, numbered `L0,L1,L2,Lq,L(q+1),L(q+2),H0,H2,Hq,H(q+2)`. -/
def twoRails (i j : Fin 10) : Prop :=
  j = i ∨ (i,j) ∈ ([(0,1), (1,2), (3,4), (4,5), (6,8), (7,9), (0,6), (2,7), (3,8), (5,9)] :
    List (Fin 10 × Fin 10))

instance : DecidableRel twoRails := fun i j => inferInstanceAs <| Decidable (_ ∨ (i,j) ∈ _)

/-- The generic two-rail patch contains a 16-cycle in any graph that contains it. -/
theorem ofTwoRails {G : SimpleGraph W} (left right : Fin 10 → W)
    (hl : Function.Injective left) (hr : Function.Injective right) (hd : ∀ i j, left i ≠ right j)
    (edge : ∀ i j, twoRails i j → G.Adj (left i) (right j)) :
    ∃ (w : W) (c : G.Walk w w), c.IsCycle ∧ c.length = 16 :=
  cycle_of_patch left right hl hr hd twoRails edge (false,0)
    [(true,1), (false,1), (true,2), (false,2), (true,7), (false,7), (true,9), (false,5),
     (true,5), (false,4), (true,4), (false,3), (true,8), (false,6), (true,6)]
    16 (by decide) (by decide) (by decide) (by decide)

/-- The incidences for the multiplier `−2`, numbered `L0,L(-1),L(-2),H0,H(-2)`. -/
def negativeDoubling (i j : Fin 5) : Prop :=
  j = i ∨ (i,j) ∈ ([(3,4), (2,1), (1,0), (0,3), (2,4)] : List (Fin 5 × Fin 5))

instance : DecidableRel negativeDoubling := fun i j =>
  inferInstanceAs <| Decidable (_ ∨ (i,j) ∈ _)

/-- The patch for the multiplier `−2` contains an 8-cycle. -/
theorem ofNegativeDoubling {G : SimpleGraph W} (left right : Fin 5 → W)
    (hl : Function.Injective left) (hr : Function.Injective right) (hd : ∀ i j, left i ≠ right j)
    (edge : ∀ i j, negativeDoubling i j → G.Adj (left i) (right j)) :
    ∃ (w : W) (c : G.Walk w w), c.IsCycle ∧ c.length = 8 :=
  cycle_of_patch left right hl hr hd negativeDoubling edge (false,0)
    [(true,3), (false,3), (true,4), (false,2), (true,1), (false,1), (true,0)]
    8 (by decide) (by decide) (by decide) (by decide)

/-- The three-column, four-rail inversion patch. Even rows go forward and odd rows backward. -/
def alternatingRails (i j : Fin 3 × Fin 4) : Prop :=
  j = i ∨ (i.1 = j.1 ∧ i.2.val + 1 = j.2.val) ∨
    (i.2 = j.2 ∧ (if i.2.val % 2 = 0 then i.1.val + 1 = j.1.val else j.1.val + 1 = i.1.val))

instance : DecidableRel alternatingRails := fun i j => by unfold alternatingRails; infer_instance

/-- Four alternating rails force a 16-cycle. -/
theorem ofAlternatingRails {G : SimpleGraph W} (left right : Fin 3 × Fin 4 → W)
    (hl : Function.Injective left) (hr : Function.Injective right) (hd : ∀ i j, left i ≠ right j)
    (edge : ∀ i j, alternatingRails i j → G.Adj (left i) (right j)) :
    ∃ (w : W) (c : G.Walk w w), c.IsCycle ∧ c.length = 16 :=
  cycle_of_patch left right hl hr hd alternatingRails edge (false,(0,0))
    [(true,(1,0)), (false,(1,0)), (true,(2,0)), (false,(2,0)), (true,(2,1)), (false,(2,1)),
     (true,(2,2)), (false,(2,2)), (true,(2,3)), (false,(2,3)), (true,(1,3)), (false,(1,2)),
     (true,(1,2)), (false,(1,1)), (true,(0,1))]
    16 (by decide) (by decide) (by decide) (by decide)

section Group

variable {Γ : Type*} [Group Γ]

/-- The multiplicative Haar graph for the normalized shifts `1`, `u`, `v`. -/
def haarGraph (u v : Γ) : SimpleGraph (Bool × Γ) where
  Adj := patchAdj (fun i j => j = i ∨ j = i * u ∨ j = i * v)
  symm := ⟨by rintro ⟨(_ | _), _⟩ ⟨(_ | _), _⟩ h <;> exact h⟩
  loopless := ⟨by rintro ⟨(_ | _), _⟩ <;> simp [patchAdj]⟩

private theorem pow_mul_ne_pow {u v : Γ} (hu : u ∉ Subgroup.zpowers v) (a b : ℤ) :
    v ^ a * u ≠ v ^ b := by
  intro h
  apply hu
  refine Subgroup.mem_zpowers_iff.mpr ⟨b - a, ?_⟩
  rw [sub_eq_add_neg, add_comm, zpow_add, ← h]
  group

private theorem power_right_cancel {u v : Γ} {a b : ℤ}
    (h : v ^ a * u = v ^ b * u) : v ^ a = v ^ b := mul_right_cancel h

private def baseLabels (v c : Γ) (p : Bool × Fin 3) : Γ :=
  if p.1 then c * v ^ p.2.val else v ^ p.2.val

private theorem baseLabels_injective (v c : Γ) (hm : 3 ≤ orderOf v)
    (hc : ∀ d : ℤ, -2 ≤ d → d ≤ 2 → c ≠ v ^ d) : Function.Injective (baseLabels v c) := by
  have power_inj (i j : Fin 3) (h : v ^ i.val = v ^ j.val) : i = j :=
    Fin.ext (pow_injOn_Iio_orderOf (lt_of_lt_of_le i.isLt hm) (lt_of_lt_of_le j.isLt hm) h)
  have apart (i j : Fin 3) : c * v ^ i.val ≠ v ^ j.val := by
    intro h
    have hi := i.isLt
    have hj := j.isLt
    apply hc ((j.val : ℤ) - i.val) (by omega) (by omega)
    calc
      c = (c * v ^ i.val) * (v ^ i.val)⁻¹ := by group
      _ = v ^ j.val * (v ^ i.val)⁻¹ := by rw [h]
      _ = v ^ ((j.val : ℤ) - i.val) := by rw [zpow_sub, zpow_natCast, zpow_natCast]
  rintro ⟨(_ | _),i⟩ ⟨(_ | _),j⟩ h
  · exact Prod.ext rfl (power_inj i j h)
  · exact (apart j i h.symm).elim
  · exact (apart i j h).elim
  · exact Prod.ext rfl (power_inj i j (mul_left_cancel h))

private def fullLabels (u v c : Γ) (p : Bool × Bool × Fin 3) : Γ :=
  if p.1 then baseLabels v c p.2 * u else baseLabels v c p.2

private theorem fullLabels_injective (u v c : Γ) (hm : 3 ≤ orderOf v) (hc : Commute v c)
    (hnc : ¬ Commute u v) (hd : ∀ d : ℤ, -2 ≤ d → d ≤ 2 → c ≠ v ^ d) :
    Function.Injective (fullLabels u v c) := by
  have hb := baseLabels_injective v c hm hd
  have central (b : Bool × Fin 3) : Commute (baseLabels v c b) v := by
    rcases b with ⟨(_ | _), i⟩
    · exact Commute.pow_self v i.val
    · exact hc.symm.mul_left (Commute.pow_self v i.val)
  have apart (a b : Bool × Fin 3) : baseLabels v c a * u ≠ baseLabels v c b := by
    intro h
    have he : (baseLabels v c a)⁻¹ * baseLabels v c b = u := by rw [← h]; group
    exact hnc (he ▸ (central a).inv_left.mul_left (central b))
  rintro ⟨(_ | _),i⟩ ⟨(_ | _),j⟩ h
  · exact Prod.ext rfl (hb h)
  · exact (apart j i h.symm).elim
  · exact (apart i j h).elim
  · exact Prod.ext rfl (hb (mul_right_cancel h))

private def twoRailCoordinates (i : Fin 10) : Bool × Bool × Fin 3 :=
  match i.val with
  | 0 => (false,false,0)
  | 1 => (false,false,1)
  | 2 => (false,false,2)
  | 3 => (false,true,0)
  | 4 => (false,true,1)
  | 5 => (false,true,2)
  | 6 => (true,false,0)
  | 7 => (true,false,2)
  | 8 => (true,true,0)
  | _ => (true,true,2)

private theorem twoRailCoordinates_injective : Function.Injective twoRailCoordinates := by decide

/-- If the conjugate gives a disjoint translated three-vertex window, two rails give a 16-cycle. -/
theorem ofGenericConjugate (u v c : Γ) (hm : 3 ≤ orderOf v) (hc : Commute v c)
    (hnc : ¬ Commute u v) (hd : ∀ d : ℤ, -2 ≤ d → d ≤ 2 → c ≠ v ^ d)
    (h : u * v = c * u) :
    ∃ (w : Bool × Γ) (walk : (haarGraph u v).Walk w w), walk.IsCycle ∧ walk.length = 16 := by
  let f := fullLabels u v c ∘ twoRailCoordinates
  have hf : Function.Injective f := (fullLabels_injective u v c hm hc hnc hd).comp twoRailCoordinates_injective
  refine ofTwoRails (fun i => (false, f i)) (fun i => (true, f i))
    (fun _ _ e => hf (Prod.mk.inj e).2) (fun _ _ e => hf (Prod.mk.inj e).2) (by simp) ?_
  intro i j e
  change f j = f i ∨ f j = f i * u ∨ f j = f i * v
  rcases e with rfl | e
  · exact Or.inl rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at e
  rcases e with e | e | e | e | e | e | e | e | e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  all_goals try exact Or.inr (Or.inl rfl)
  all_goals refine Or.inr (Or.inr ?_)
  · exact pow_succ v 0
  · exact pow_succ v 1
  · change c * v ^ (1 : ℕ) = (c * v ^ (0 : ℕ)) * v
    simp
  · change c * v ^ (2 : ℕ) = (c * v ^ (1 : ℕ)) * v
    simp [pow_two, mul_assoc]
  · change (c * v ^ (0 : ℕ)) * u = (v ^ (0 : ℕ) * u) * v
    simpa only [pow_zero, mul_one, one_mul] using h.symm
  · change (c * v ^ (2 : ℕ)) * u = (v ^ (2 : ℕ) * u) * v
    rw [mul_assoc (v ^ (2 : ℕ)), h, ← mul_assoc, (hc.pow_left 2).eq]

/-- The multiplier 2 in a multiplicative Haar graph. -/
theorem ofDoublingMultiplier (u v : Γ) (hu : u ≠ 1) (hv : v ≠ 1) (huv : u ≠ v)
    (h : u * v = v ^ (2 : ℤ) * u) :
    ∃ (w : Bool × Γ) (c : (haarGraph u v).Walk w w), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  refine ofLocalRelation (· * u) (· * v) (fun _ _ e => mul_right_cancel e) ?_ ?_
    (fun _ e => huv (mul_left_cancel e)) (false, ·) (true, ·)
    (fun _ _ e => (Prod.mk.inj e).2) (fun _ _ e => (Prod.mk.inj e).2) (by simp)
    (fun _ => Or.inl rfl) (fun _ => Or.inr (Or.inl rfl)) (fun _ => Or.inr (Or.inr rfl)) 1 ?_
  · intro i e
    exact hu (mul_left_cancel (show i * u = i * 1 by simpa only [mul_one] using e.symm))
  · intro i e
    exact hv (mul_left_cancel (show i * v = i * 1 by simpa only [mul_one] using e.symm))
  · simpa only [one_mul, zpow_two] using h.symm

private def negativeDoublingLabels (u v : Γ) (i : Fin 5) : Γ :=
  match i.val with
  | 0 => v ^ (0 : ℤ)
  | 1 => v ^ (-1 : ℤ)
  | 2 => v ^ (-2 : ℤ)
  | 3 => v ^ (0 : ℤ) * u
  | _ => v ^ (-2 : ℤ) * u

private theorem negativeDoublingLabels_injective (u v : Γ)
    (hu : u ∉ Subgroup.zpowers v) (hm : 3 ≤ orderOf v) :
    Function.Injective (negativeDoublingLabels u v) := by
  have hsmall : ∀ d : ℤ, 0 < d → d ≤ 2 → ¬ (orderOf v : ℤ) ∣ d := by
    intro d hd hd' h
    have hm' : (3 : ℤ) ≤ orderOf v := by exact_mod_cast hm
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0 ≤ d) (by omega : d < orderOf v) h
    omega
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals simp only [negativeDoublingLabels] at h
  all_goals exfalso
  all_goals try exact pow_mul_ne_pow hu _ _ h
  all_goals try exact pow_mul_ne_pow hu _ _ h.symm
  all_goals try replace h := power_right_cancel h
  all_goals rw [← orderOf_dvd_sub_iff_zpow_eq_zpow] at h
  all_goals
    have h' := dvd_neg.mpr h
    ring_nf at h h'
    solve
    | exact hsmall 1 (by decide) (by decide) h
    | exact hsmall 2 (by decide) (by decide) h
    | exact hsmall 1 (by decide) (by decide) h'
    | exact hsmall 2 (by decide) (by decide) h'

/-- The multiplier −2 in a multiplicative Haar graph. -/
theorem ofNegativeDoublingMultiplier (u v : Γ)
    (hu : u ∉ Subgroup.zpowers v) (hm : 3 ≤ orderOf v)
    (h : u * v = v ^ (-2 : ℤ) * u) :
    ∃ (w : Bool × Γ) (c : (haarGraph u v).Walk w w), c.IsCycle ∧ c.length = 8 := by
  let f := negativeDoublingLabels u v
  have hf : Function.Injective f := negativeDoublingLabels_injective u v hu hm
  refine ofNegativeDoubling (fun i => (false, f i)) (fun i => (true, f i))
    (fun _ _ e => hf (Prod.mk.inj e).2) (fun _ _ e => hf (Prod.mk.inj e).2) (by simp) ?_
  intro i j e
  change f j = f i ∨ f j = f i * u ∨ f j = f i * v
  rcases e with rfl | e
  · exact Or.inl rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at e
  rcases e with e | e | e | e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  all_goals try exact Or.inr (Or.inl rfl)
  all_goals refine Or.inr (Or.inr ?_)
  · change v ^ (-2 : ℤ) * u = (v ^ (0 : ℤ) * u) * v
    rw [mul_assoc, h, zpow_zero, one_mul]
  · change v ^ (-1 : ℤ) = v ^ (-2 : ℤ) * v
    group
  · change v ^ (0 : ℤ) = v ^ (-1 : ℤ) * v
    group

private def cycleShift (n : ℕ) (i j : Fin (n+2)) : Prop := j = i ∨ j = i+1

private instance (n : ℕ) : DecidableRel (cycleShift n) := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))

private theorem cycleShift_embed {G : SimpleGraph (Bool × Γ)} (u : Γ) (n : ℕ)
    (hn : orderOf u = n+2)
    (edgeId : ∀ g, G.Adj (false,g) (true,g))
    (edgeU : ∀ g, G.Adj (false,g) (true,g*u)) :
    let f (i : Fin (n+2)) := u ^ i.val
    Function.Injective f ∧ ∀ i j, cycleShift n i j → G.Adj (false,f i) (true,f j) := by
  dsimp only
  refine ⟨fun i j e => Fin.ext (pow_injOn_Iio_orderOf (hn.symm ▸ i.isLt) (hn.symm ▸ j.isLt) e), ?_⟩
  rintro i j (rfl | rfl)
  · exact edgeId _
  · have hpow : u ^ (i+1 : Fin (n+2)).val = u ^ i.val * u := by
      rw [Fin.val_add, Fin.val_one]
      have hp := pow_mod_orderOf u (i.val+1)
      rw [hn] at hp
      exact hp.trans (pow_succ u i.val)
    rw [hpow]
    exact edgeU _

/-- Alternating the identity with a shift of order two or four gives a 4- or 8-cycle. -/
theorem ofShiftFourthPower {G : SimpleGraph (Bool × Γ)} (u : Γ) (hu : u ≠ 1) (hu4 : u ^ 4 = 1)
    (edgeId : ∀ g, G.Adj (false,g) (true,g))
    (edgeU : ∀ g, G.Adj (false,g) (true,g*u)) :
    ∃ (w : Bool × Γ) (c : G.Walk w w), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  have huorder : orderOf u = 2 ∨ orderOf u = 4 := by
    have d : orderOf u ∣ 2^2 := orderOf_dvd_of_pow_eq_one hu4
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
    have hi : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · exact (hu (orderOf_eq_one_iff.mp he)).elim
    · exact Or.inl he
    · exact Or.inr he
  rcases huorder with ho | ho
  · obtain ⟨hinj, hed⟩ := cycleShift_embed u 0 ho edgeId edgeU
    obtain ⟨w, c, hc, hc4⟩ := cycle_of_patch (fun i : Fin 2 => (false,u ^ i.val))
      (fun i : Fin 2 => (true,u ^ i.val)) (fun _ _ e => hinj (Prod.mk.inj e).2)
      (fun _ _ e => hinj (Prod.mk.inj e).2) (by simp) (cycleShift 0) hed
      (false,0) [(true,1),(false,1),(true,0)] 4 (by decide) (by decide) (by decide) (by decide)
    exact ⟨w, c, hc, Or.inl hc4⟩
  · obtain ⟨hinj, hed⟩ := cycleShift_embed u 2 ho edgeId edgeU
    obtain ⟨w, c, hc, hc8⟩ := cycle_of_patch (fun i : Fin 4 => (false,u ^ i.val))
      (fun i : Fin 4 => (true,u ^ i.val)) (fun _ _ e => hinj (Prod.mk.inj e).2)
      (fun _ _ e => hinj (Prod.mk.inj e).2) (by simp) (cycleShift 2) hed
      (false,0) [(true,1),(false,1),(true,2),(false,2),(true,3),(false,3),(true,0)]
      8 (by decide) (by decide) (by decide) (by decide)
    exact ⟨w, c, hc, Or.inr hc8⟩

private theorem commute_square_of_inversion (u v : Γ) (h : u*v = v⁻¹*u) : Commute (u^2) v := by
  have hflip : SemiconjBy u v⁻¹ (v⁻¹)⁻¹ := SemiconjBy.inv_right_iff.mpr h
  have hinv : u * v⁻¹ = v * u := by simpa only [inv_inv] using hflip.eq
  calc
    u ^ 2 * v = u * (u * v) := by rw [pow_two, mul_assoc]
    _ = u * (v⁻¹ * u) := congrArg (u * ·) h
    _ = v * (u * u) := by rw [← mul_assoc, hinv, mul_assoc]
    _ = v * u^2 := by rw [pow_two]

private theorem oddRows_invert (u v : Γ) (h : u*v = v⁻¹*u) : u^3*v = v⁻¹*u^3 := by
  have hu3 : u ^ 3 = u * u ^ 2 := (pow_succ u 2).trans (Commute.pow_self u 2).eq
  calc
    u ^ 3 * v = u * (u ^ 2 * v) := by rw [hu3, mul_assoc]
    _ = u * (v * u ^ 2) := by rw [(commute_square_of_inversion u v h).eq]
    _ = v⁻¹ * u^3 := by rw [← mul_assoc, h, mul_assoc, ← hu3]

private theorem not_mem_zpowers_of_inversion (a v : Γ) (hm : 3 ≤ orderOf v)
    (h : a*v = v⁻¹*a) : a ∉ Subgroup.zpowers v := by
  intro he
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp he
  rw [(Commute.zpow_self v j).eq] at h
  have hi := mul_right_cancel h
  have hs : v ^ 2 = 1 := (pow_two v).trans ((congrArg (· * v) hi).trans (inv_mul_cancel v))
  have := orderOf_le_of_pow_eq_one (by decide : 0 < 2) hs
  omega

private def inversionLabels (u v : Γ) (i : Fin 3 × Fin 4) : Γ := v ^ i.1.val * u ^ i.2.val

private theorem inversionLabels_injective (u v : Γ) (hm : 3 ≤ orderOf v)
    (hno : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → u^j ∉ Subgroup.zpowers v) :
    Function.Injective (inversionLabels u v) := by
  have hrow : ∀ (i j : Fin 3 × Fin 4), j.2.val < i.2.val →
      inversionLabels u v i ≠ inversionLabels u v j := by
    rintro ⟨i,k⟩ ⟨j,l⟩ hlt he
    change v ^ i.val * u ^ k.val = v ^ j.val * u ^ l.val at he
    change l.val < k.val at hlt
    have hdiff := hno (k.val-l.val) (by omega) (by have := k.isLt; omega)
    apply hdiff
    refine Subgroup.mem_zpowers_iff.mpr ⟨(j.val : ℤ) - i.val, ?_⟩
    calc
      v ^ ((j.val : ℤ) - i.val) = (v ^ i.val)⁻¹ * v ^ j.val := by
        simp only [sub_eq_add_neg, zpow_add, zpow_natCast, zpow_neg]
        exact (Commute.pow_pow_self v _ _).inv_right.eq
      _ = (v ^ i.val)⁻¹ * (v ^ j.val * u ^ l.val) * (u ^ l.val)⁻¹ := by group
      _ = (v ^ i.val)⁻¹ * (v ^ i.val * u ^ k.val) * (u ^ l.val)⁻¹ := by rw [he]
      _ = u ^ (k.val-l.val) := by rw [pow_sub _ (le_of_lt hlt)]; group
  rintro ⟨i,k⟩ ⟨j,l⟩ he
  have heq : k = l := by
    rcases lt_trichotomy k.val l.val with h | h | h
    · exact (hrow (j,l) (i,k) h he.symm).elim
    · exact Fin.ext h
    · exact (hrow (i,k) (j,l) h he).elim
  subst l
  have e : v ^ i.val = v ^ j.val := mul_right_cancel he
  have hi : i = j := Fin.ext (pow_injOn_Iio_orderOf (lt_of_lt_of_le i.isLt hm) (lt_of_lt_of_le j.isLt hm) e)
  subst j
  rfl

/-- Conjugating a shift to its inverse also forces a 4-, 8-, or 16-cycle. -/
theorem ofInversionMultiplier (u v : Γ) (hu : u ≠ 1) (hm : 3 ≤ orderOf v)
    (h : u*v = v⁻¹*u) : ∃ (w : Bool × Γ) (c : (haarGraph u v).Walk w w), c.IsCycle ∧
      (c.length = 4 ∨ c.length = 8 ∨ c.length = 16) := by
  by_cases hs : u^2 ∈ Subgroup.zpowers v
  · obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hs
    have hc : u*v*u⁻¹ = v⁻¹ := by rw [h]; group
    have hfixed : u^2 = (u^2)⁻¹ := by
      calc
        u^2 = u * (u^2) * u⁻¹ := by group
        _ = (u*v*u⁻¹)^j := by rw [conj_zpow, hj]
        _ = (u^2)⁻¹ := by rw [hc, inv_zpow, hj]
    have h4 : u^4 = 1 := by calc
      u^4 = u^2 * u^2 := by rw [← pow_add]
      _ = u^2 * (u^2)⁻¹ := congrArg (u^2 * ·) hfixed
      _ = 1 := mul_inv_cancel _
    obtain ⟨w,c,hc',hcl⟩ := ofShiftFourthPower u hu h4
      (G := haarGraph u v) (fun _ => Or.inl rfl) (fun _ => Or.inr (Or.inl rfl))
    exact ⟨w,c,hc',hcl.imp_right Or.inl⟩
  · have hn1 : u ∉ Subgroup.zpowers v := not_mem_zpowers_of_inversion u v hm h
    have hn3 : u^3 ∉ Subgroup.zpowers v := not_mem_zpowers_of_inversion (u^3) v hm (oddRows_invert u v h)
    have hno (j : ℕ) (h1 : 1 ≤ j) (h3 : j ≤ 3) : u^j ∉ Subgroup.zpowers v := by
      have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj with rfl | rfl | rfl
      · simpa only [pow_one] using hn1
      · exact hs
      · exact hn3
    let f := inversionLabels u v
    have hf : Function.Injective f := inversionLabels_injective u v hm hno
    have hrail (i : Fin 4) : u ^ i.val * v = (if i.val % 2 = 0 then v else v⁻¹) * u ^ i.val := by
      fin_cases i
      · simp
      · simpa using h
      · exact (commute_square_of_inversion u v h).eq
      · exact oddRows_invert u v h
    have hedge : ∀ i j, alternatingRails i j → (haarGraph u v).Adj (false,f i) (true,f j) := by
      rintro ⟨i,k⟩ ⟨j,l⟩ hmem
      change v ^ j.val*u ^ l.val = v ^ i.val*u ^ k.val ∨
        v ^ j.val*u ^ l.val = v ^ i.val*u ^ k.val*u ∨
        v ^ j.val*u ^ l.val = v ^ i.val*u ^ k.val*v
      rcases hmem with e | ⟨e, e'⟩ | ⟨e, e'⟩
      · cases e
        exact Or.inl rfl
      · change i = j at e
        change k.val+1 = l.val at e'
        subst j
        exact Or.inr (Or.inl (by rw [← e', pow_succ, mul_assoc]))
      · change k = l at e
        subst l
        apply Or.inr ∘ Or.inr
        rw [mul_assoc, hrail]
        change (if k.val % 2 = 0 then i.val+1 = j.val else j.val+1 = i.val) at e'
        by_cases hk : k.val % 2 = 0
        · simp only [if_pos hk] at e' ⊢
          rw [← e', pow_succ, mul_assoc]
        · simp only [if_neg hk] at e' ⊢
          rw [← e', pow_succ]
          group
    obtain ⟨w,c,hc,hcl⟩ := ofAlternatingRails (G := haarGraph u v) (fun i => (false,f i)) (fun i => (true,f i))
      (fun _ _ e => hf (Prod.mk.inj e).2) (fun _ _ e => hf (Prod.mk.inj e).2) (by simp) hedge
    exact ⟨w,c,hc,Or.inr (Or.inr hcl)⟩

/-- The commuting case comes from the four-cell matching theorem. -/
theorem ofCommute (u v : Γ) (hu : u ≠ 1) (hv : v ≠ 1) (huv : u ≠ v)
    (hcomm : Commute u v) : ∃ (w : Bool × Γ) (c : (haarGraph u v).Walk w w), c.IsCycle ∧
      (c.length = 4 ∨ c.length = 8 ∨ c.length = 16) := by
  have pointwise (x : Γ) : x * v * u = x * u * v := by rw [mul_assoc, hcomm.symm.eq, ← mul_assoc]
  have h := Erdos64Rectangle.ofLocalCommutation (G := haarGraph u v) (· * u) (· * v)
    (fun _ _ e => mul_right_cancel e) (fun _ _ e => mul_right_cancel e)
    (fun i e => hu (mul_left_cancel (show i * u = i * 1 by simpa only [mul_one] using e.symm)))
    (fun i e => hv (mul_left_cancel (show i * v = i * 1 by simpa only [mul_one] using e.symm)))
    (fun _ e => huv (mul_left_cancel e)) (false, ·) (true, ·)
    (fun _ _ e => (Prod.mk.inj e).2) (fun _ _ e => (Prod.mk.inj e).2) (by simp)
    (fun _ => Or.inl rfl) (fun _ => Or.inr (Or.inl rfl)) (fun _ => Or.inr (Or.inr rfl))
    1 (pointwise _) (pointwise _) (pointwise _) (pointwise _)
  obtain ⟨k,w,c,hk2,hk4,hc,hl⟩ := h
  have cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases cases with rfl | rfl | rfl
  · exact ⟨w,c,hc,Or.inl hl⟩
  · exact ⟨w,c,hc,Or.inr (Or.inl hl)⟩
  · exact ⟨w,c,hc,Or.inr (Or.inr hl)⟩

/-- If one shift commutes with its conjugate by the other, the Haar graph has a 4-, 8-,
or 16-cycle. The group may have even order. -/
theorem ofCommutingConjugate [Finite Γ] (u v : Γ) (hu : u ≠ 1) (hv : v ≠ 1) (huv : u ≠ v)
    (hconj : Commute v (u * v * u⁻¹)) :
    ∃ (w : Bool × Γ) (c : (haarGraph u v).Walk w w), c.IsCycle ∧
      (c.length = 4 ∨ c.length = 8 ∨ c.length = 16) := by
  by_cases hcomm : Commute u v
  · exact ofCommute u v hu hv huv hcomm
  have hnc : u * v ≠ v * u := hcomm
  by_cases hm : 3 ≤ orderOf v
  · let conjugate := u * v * u⁻¹
    have h : u * v = conjugate * u := by dsimp [conjugate]; group
    by_cases he : ∃ d : ℤ, -2 ≤ d ∧ d ≤ 2 ∧ conjugate = v^d
    · obtain ⟨d, hd0, hd1, hd⟩ := he
      rw [hd] at h
      have hd_cases : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases hd_cases with rfl | rfl | rfl | rfl | rfl
      · have hz : u ∉ Subgroup.zpowers v := by
          intro hmem
          obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
          exact hnc (Commute.zpow_self v j).eq
        obtain ⟨w, c, hc, hlength⟩ := ofNegativeDoublingMultiplier u v hz hm h
        exact ⟨w, c, hc, Or.inr (Or.inl hlength)⟩
      · exact ofInversionMultiplier u v hu hm (by simpa only [zpow_neg, zpow_one] using h)
      · exact (hv (mul_left_cancel (show u * v = u * 1 by simpa only [zpow_zero, one_mul, mul_one] using h))).elim
      · exact (hnc (by simpa only [zpow_one] using h)).elim
      · obtain ⟨w, c, hc, hlength⟩ := ofDoublingMultiplier u v hu hv huv h
        exact ⟨w, c, hc, hlength.imp_right Or.inl⟩
    · obtain ⟨w, c, hc, hlength⟩ := ofGenericConjugate u v conjugate hm hconj hcomm
        (fun d hd0 hd1 hd => he ⟨d, hd0, hd1, hd⟩) h
      exact ⟨w, c, hc, Or.inr (Or.inr hlength)⟩
  · have hp := orderOf_pos v
    have h1 : orderOf v ≠ 1 := fun h => hv (orderOf_eq_one_iff.mp h)
    have h2 : orderOf v = 2 := by omega
    have hv2 : v^2 = 1 := h2 ▸ pow_orderOf_eq_one v
    have hv4 : v^4 = 1 := by rw [show (4 : ℕ) = 2+2 by decide, pow_add, hv2, one_mul]
    obtain ⟨w,c,hc,hcl⟩ := ofShiftFourthPower v hv hv4 (G := haarGraph u v)
      (fun _ => Or.inl rfl) (fun _ => Or.inr (Or.inr rfl))
    exact ⟨w,c,hc,hcl.imp_right Or.inl⟩

/-- The cyclic-normalizer case follows from the commuting-conjugate theorem. -/
theorem ofCyclicNormalizer [Finite Γ] (u v : Γ) (hu : u ≠ 1) (hv : v ≠ 1) (huv : u ≠ v)
    (hnormal : u * v * u⁻¹ ∈ Subgroup.zpowers v) :
    ∃ (w : Bool × Γ) (c : (haarGraph u v).Walk w w), c.IsCycle ∧
      (c.length = 4 ∨ c.length = 8 ∨ c.length = 16) := by
  apply ofCommutingConjugate u v hu hv huv
  obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.mp hnormal
  rw [← hq]
  exact (Commute.zpow_self v q).symm

/-- The noncommuting odd-order setting appears in the regular group reduction of Erdős 64. -/
theorem ofOddCyclicNormalizer [Finite Γ] (u v : Γ) (_odd : Odd (Nat.card Γ))
    (hnc : u * v ≠ v * u)
    (hnormal : u * v * u⁻¹ ∈ Subgroup.zpowers v) :
    ∃ (w : Bool × Γ) (c : (haarGraph u v).Walk w w), c.IsCycle ∧
      (c.length = 4 ∨ c.length = 8 ∨ c.length = 16) := by
  have hu : u ≠ 1 := fun h => hnc (by rw [h, one_mul, mul_one])
  have hv : v ≠ 1 := fun h => hnc (by rw [h, one_mul, mul_one])
  have huv : u ≠ v := fun h => hnc (by rw [h])
  exact ofCyclicNormalizer u v hu hv huv hnormal

/-- The Haar graph with three specified shifts, before normalizing by one of them. -/
def threeShiftGraph (shifts : Fin 3 → Γ) : SimpleGraph (Bool × Γ) where
  Adj := patchAdj (fun i j => ∃ a, j = i * shifts a)
  symm := ⟨by rintro ⟨(_ | _), _⟩ ⟨(_ | _), _⟩ h <;> exact h⟩
  loopless := ⟨by rintro ⟨(_ | _), _⟩ <;> simp [patchAdj]⟩

/-- Two shifts in the same coset of an abelian normal subgroup force a 4-, 8-, or 16-cycle. -/
theorem ofAbelianNormalCoalescence [Finite Γ] (shifts : Fin 3 → Γ)
    (hshifts : Function.Injective shifts) (N : Subgroup Γ) [N.Normal] [IsMulCommutative N]
    (i j : Fin 3) (hne : i ≠ j) (he : QuotientGroup.mk' N (shifts i) = QuotientGroup.mk' N (shifts j)) :
    ∃ (w : Bool × Γ) (c : (threeShiftGraph shifts).Walk w w), c.IsCycle ∧
      (c.length = 4 ∨ c.length = 8 ∨ c.length = 16) := by
  have third : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k, hki, hkj⟩ := third i j hne
  let u := shifts k * (shifts i)⁻¹
  let v := shifts j * (shifts i)⁻¹
  have hu : u ≠ 1 := fun h => hki (hshifts (eq_of_mul_inv_eq_one h))
  have hv : v ≠ 1 := fun h => hne (hshifts (eq_of_mul_inv_eq_one h)).symm
  have huv : u ≠ v := fun h => hkj (hshifts (mul_right_cancel h))
  have hvN : v ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' N v = 1
    simp only [v, map_mul, map_inv, he, mul_inv_cancel]
  have hcN : u * v * u⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance v hvN u
  have hc : Commute v (u * v * u⁻¹) := setLike_mul_comm hvN hcN
  let f (p : Bool × Γ) : Bool × Γ := (p.1, if p.1 then p.2 * shifts i else p.2)
  have fe (x y : Γ) (h : y = x ∨ y = x*u ∨ y = x*v) : ∃ a, y * shifts i = x * shifts a := by
    rcases h with rfl | rfl | rfl
    · exact ⟨i, rfl⟩
    · exact ⟨k, by dsimp only [u]; group⟩
    · exact ⟨j, by dsimp only [v]; group⟩
  let hom : haarGraph u v →g threeShiftGraph shifts := ⟨f, by
    rintro ⟨(_ | _),x⟩ ⟨(_ | _),y⟩ h
    · exact h.elim
    · exact fe x y h
    · exact fe y x h
    · exact h.elim⟩
  have hf : Function.Injective hom := by
    change Function.Injective f
    rintro ⟨(_ | _),x⟩ ⟨(_ | _),y⟩ h
    · exact Prod.ext rfl (Prod.mk.inj h).2
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · exact Prod.ext rfl (mul_right_cancel (Prod.mk.inj h).2)
  obtain ⟨w,c,hc,hlen⟩ := ofCommutingConjugate u v hu hv huv hc
  exact ⟨hom w, c.map hom, hc.map hf, by simpa only [Walk.length_map] using hlen⟩

/-- Every three-shift Haar graph on a finite group with an abelian subgroup of index two
contains a 4-, 8-, or 16-cycle. -/
theorem ofAbelianIndexTwo [Finite Γ] (shifts : Fin 3 → Γ) (hshifts : Function.Injective shifts)
    (N : Subgroup Γ) [IsMulCommutative N] (hN : N.index = 2) :
    ∃ (w : Bool × Γ) (c : (threeShiftGraph shifts).Walk w w), c.IsCycle ∧
      (c.length = 4 ∨ c.length = 8 ∨ c.length = 16) := by
  let : N.Normal := N.normal_of_index_eq_two hN
  let q : Fin 3 → Γ ⧸ N := fun i => QuotientGroup.mk' N (shifts i)
  have h : ¬ Function.Injective q := by
    intro hq
    have hcard := Nat.card_le_card_of_injective q hq
    rw [← Subgroup.index_eq_card, hN] at hcard
    simp at hcard
  obtain ⟨i,j,he,hij⟩ := Function.not_injective_iff.mp h
  exact ofAbelianNormalCoalescence shifts hshifts N i j hij he

/-- In particular, this holds with a cyclic subgroup of index two. -/
theorem ofCyclicIndexTwo [Finite Γ] (shifts : Fin 3 → Γ) (hshifts : Function.Injective shifts)
    (N : Subgroup Γ) [IsCyclic N] (hN : N.index = 2) :
    ∃ (w : Bool × Γ) (c : (threeShiftGraph shifts).Walk w w), c.IsCycle ∧
      (c.length = 4 ∨ c.length = 8 ∨ c.length = 16) :=
  ofAbelianIndexTwo shifts hshifts N hN

end Group

end Erdos64Conjugation

#print axioms Erdos64Conjugation.ofLocalRelation
#print axioms Erdos64Conjugation.ofTwoRails
#print axioms Erdos64Conjugation.ofNegativeDoubling
#print axioms Erdos64Conjugation.ofAlternatingRails
#print axioms Erdos64Conjugation.ofGenericConjugate
#print axioms Erdos64Conjugation.ofDoublingMultiplier
#print axioms Erdos64Conjugation.ofNegativeDoublingMultiplier
#print axioms Erdos64Conjugation.ofOddCyclicNormalizer
#print axioms Erdos64Conjugation.ofInversionMultiplier
#print axioms Erdos64Conjugation.ofCyclicNormalizer
#print axioms Erdos64Conjugation.ofCommutingConjugate
#print axioms Erdos64Conjugation.ofAbelianNormalCoalescence
#print axioms Erdos64Conjugation.ofAbelianIndexTwo
#print axioms Erdos64Conjugation.ofCyclicIndexTwo
