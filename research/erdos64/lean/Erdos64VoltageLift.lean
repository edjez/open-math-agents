import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic

/-! A dyadic cycle lifts through group-labelled matchings when its total voltage
has power-of-two order. In particular this holds for every regular finite
2-group voltage lift, even with noncommuting labels. -/

open SimpleGraph Function Fin.NatCast

namespace Erdos64VoltageLift

private theorem cycle_of_orbit {X W : Type*} {H : SimpleGraph W} (f : X → X) (x : X)
    (v : X ↪ W) (edge : ∀ y, H.Adj (v y) (v (f y)))
    (h : 2 < minimalPeriod f x) : cycleGraph (minimalPeriod f x) ⊑ H := by
  let n := minimalPeriod f x
  change 2 < n at h
  let _ : NeZero n := ⟨by omega⟩
  let vertex (i : Fin n) := v (f^[i.val] x)
  have next (i : Fin n) : H.Adj (vertex i) (vertex (i + 1)) := by
    have hi : ((i+1 : Fin n) : ℕ) = (i.val + 1) % n := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
    dsimp [vertex]
    rw [hi, iterate_mod_minimalPeriod_eq, iterate_succ_apply']
    exact edge _
  refine ⟨⟨⟨vertex, ?_⟩, ?_⟩⟩
  · intro i j adj
    have one : (1 : Fin n).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rcases cycleGraph_adj'.mp adj with a | a
    · have e : i - j = 1 := Fin.ext (a.trans one.symm)
      have eq : i = j + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp e)
      rw [eq]
      exact (next j).symm
    · have e : j - i = 1 := Fin.ext (a.trans one.symm)
      have eq : j = i + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp e)
      rw [eq]
      exact next i
  · intro i j eq
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp (v.injective eq))

variable {m : ℕ} [NeZero m] {Γ : Type*} [Group Γ]

/-- Follow one oriented edge and multiply the sheet value by its voltage. -/
private def step (label : Fin m → Γ) (p : Fin m × Γ) : Fin m × Γ :=
  (p.1 + 1, p.2 * label p.1)

private theorem index_iter (label : Fin m → Γ) (p : Fin m × Γ) (k : ℕ) :
    ((step label)^[k] p).1 = p.1 + (k : Fin m) := by
  induction k with
  | zero => simp
  | succ k ih => simp [iterate_succ_apply', step, ih, add_assoc]

private theorem translate_iter (label : Fin m → Γ) (p : Fin m × Γ) (s : Γ) (k : ℕ) :
    (step label)^[k] (p.1, s * p.2) =
      (((step label)^[k] p).1, s * ((step label)^[k] p).2) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [iterate_succ_apply', ih, step, mul_assoc]

/-- Product of the edge labels in traversal order, starting at vertex zero. -/
def voltage (label : Fin m → Γ) : Γ := ((step label)^[m] (0,1)).2

private theorem laps (label : Fin m → Γ) (k : ℕ) :
    (step label)^[m*k] (0,1) = (0, voltage label ^ k) := by
  have lap (s : Γ) : (step label)^[m] (0, s) = (0, s * voltage label) := by
    simpa [index_iter, voltage] using translate_iter label (0,1) s m
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ih, lap, pow_succ]

private theorem period_eq (label : Fin m → Γ) :
    minimalPeriod (step label) (0,1) = m * orderOf (voltage label) := by
  let f := step label
  let x : Fin m × Γ := (0,1)
  change minimalPeriod f x = _
  apply Nat.dvd_antisymm
  · apply IsPeriodicPt.minimalPeriod_dvd
    change (step label)^[m * orderOf (voltage label)] (0,1) = (0,1)
    rw [laps, pow_orderOf_eq_one]
  · have divides : m ∣ minimalPeriod f x := by
      apply Fin.natCast_eq_zero.mp
      have idx := index_iter label x (minimalPeriod f x)
      change ((f^[minimalPeriod f x]) x).1 = x.1 + _ at idx
      simpa [x, iterate_minimalPeriod] using idx.symm
    obtain ⟨q,hq⟩ := divides
    have ret := iterate_minimalPeriod (f := f) (x := x)
    rw [hq] at ret ⊢
    change (step label)^[m*q] (0,1) = (0,1) at ret
    rw [laps] at ret
    exact Nat.mul_dvd_mul_left _ (orderOf_dvd_iff_pow_eq_one.mpr
      (congrArg (fun z : Fin m × Γ => z.2) ret))

/-- One circuit visits exactly m times the order of the total voltage
distinct vertices before returning. A finite total order and m ≥ 3 suffice. -/
theorem cycle_of_voltage {W : Type*} {H : SimpleGraph W} (label : Fin m → Γ)
    (v : (Fin m × Γ) ↪ W)
    (edge : ∀ i s, H.Adj (v (i,s)) (v (i+1, s * label i)))
    (size : 2 < m * orderOf (voltage label)) :
    cycleGraph (m * orderOf (voltage label)) ⊑ H := by
  rw [← period_eq] at size ⊢
  exact cycle_of_orbit (step label) (0,1) v (fun p => edge p.1 p.2) size

/-- A base cycle of length 2^a with voltage killed by 2^b lifts to a simple
cycle of length 2^k for some a ≤ k ≤ a+b. Only the matchings on this cycle
are needed. -/
theorem dyadic_lift {W : Type*} {H : SimpleGraph W} {a b : ℕ} (ha : 2 ≤ a)
    (label : Fin (2^a) → Γ) (v : (Fin (2^a) × Γ) ↪ W)
    (edge : ∀ i s, H.Adj (v (i,s)) (v (i+1, s * label i)))
    (closed : voltage label ^ (2^b) = 1) :
    ∃ k, a ≤ k ∧ k ≤ a+b ∧ cycleGraph (2^k) ⊑ H := by
  obtain ⟨j,hj,horder⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (orderOf_dvd_iff_pow_eq_one.mpr closed)
  have size : 2 < 2^a * orderOf (voltage label) := by
    rw [horder, ← pow_add]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ a+j by omega)
    omega
  have copy := cycle_of_voltage label v edge size
  rw [horder, ← pow_add] at copy
  exact ⟨a+j, by omega, by omega, copy⟩

/-- A graph containing all the group-labelled matchings of a 2-group lift
inherits the dyadic cycle conclusion from its base graph. -/
theorem two_group_lift {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (group2 : IsPGroup 2 Γ) (fiber : (V × Γ) ↪ W)
    (volts : V → V → Γ)
    (liftEdge : ∀ ⦃u v⦄, G.Adj u v → ∀ s, H.Adj (fiber (u,s)) (fiber (v,s * volts u v)))
    {a : ℕ} (ha : 2 ≤ a) (base : cycleGraph (2^a) ⊑ G) :
    ∃ k, a ≤ k ∧ cycleGraph (2^k) ⊑ H := by
  obtain ⟨c⟩ := base
  let label (i : Fin (2^a)) := volts (c i) (c (i+1))
  let v : (Fin (2^a) × Γ) ↪ W :=
    ⟨fun p => fiber (c p.1,p.2), by
      intro p q e
      have pq := fiber.injective e
      exact Prod.ext (c.injective (congrArg Prod.fst pq)) (congrArg (fun z : V × Γ => z.2) pq)⟩
  obtain ⟨b,hb⟩ := isPGroup_iff_pow_pow_eq_one.mp group2 (voltage label)
  have n : 1 < 2^a := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    omega
  have edge (i : Fin (2^a)) (s : Γ) : H.Adj (v (i,s)) (v (i+1,s * label i)) := by
    apply liftEdge (c.toHom.map_rel' ?_) s
    apply cycleGraph_adj'.mpr
    right
    rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt n]
  obtain ⟨k,lo,_,h⟩ := dyadic_lift ha label v edge hb
  exact ⟨k,lo,h⟩

section PermutationSheets

variable {S : Type*}

/-- Advance one edge in a cover with possibly nonregular sheet permutations. -/
private def advance (labels : Fin m → Equiv.Perm S) (p : Fin m × S) : Fin m × S :=
  (p.1+1, labels p.1 p.2)

/-- Transport from position i through k consecutive labelled edges. -/
def transport (labels : Fin m → Equiv.Perm S) (i : Fin m) : ℕ → Equiv.Perm S
  | 0 => Equiv.refl S
  | k+1 => (transport labels i k).trans (labels (i+(k : Fin m)))

private theorem advance_iter (labels : Fin m → Equiv.Perm S) (i : Fin m) (s : S) (k : ℕ) :
    (advance labels)^[k] (i,s) = (i+(k : Fin m), transport labels i k s) := by
  induction k with
  | zero => simp [transport]
  | succ k ih => simp [iterate_succ_apply', ih, advance, transport, add_assoc]

/-- Exact length of the lift through a chosen sheet. Its multiplier is that
sheet's orbit length under one circuit of the base cycle. -/
theorem cycle_of_sheet {W : Type*} {H : SimpleGraph W}
    (labels : Fin m → Equiv.Perm S) (s : S)
    (v : (Fin m × S) ↪ W)
    (edge : ∀ i t, H.Adj (v (i,t)) (v (i+1,labels i t)))
    (b : ℕ) (hb : minimalPeriod (transport labels 0 m) s = b) (size : 2 < m*b) :
    cycleGraph (m*b) ⊑ H := by
  let f := advance labels
  let x : Fin m × S := (0,s)
  let T : S → S := transport labels 0 m
  have lap (t : S) : f^[m] (0,t) = (0,T t) := by
    simpa [f,T] using advance_iter labels 0 t m
  have laps (k : ℕ) : f^[m*k] x = (0,T^[k] s) := by
    induction k with
    | zero => simp [x]
    | succ k ih => rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ih, lap, iterate_succ_apply']
  have pd : minimalPeriod f x = m*b := by
    apply Nat.dvd_antisymm
    · apply IsPeriodicPt.minimalPeriod_dvd
      change f^[m*b] x = x
      rw [laps, ← hb]
      simp [x,T,iterate_minimalPeriod]
    · have d : m ∣ minimalPeriod f x := by
        apply Fin.natCast_eq_zero.mp
        have h := advance_iter labels 0 s (minimalPeriod f x)
        change f^[minimalPeriod f x] x = _ at h
        rw [iterate_minimalPeriod] at h
        simpa [x] using (congrArg Prod.fst h).symm
      obtain ⟨q,hq⟩ := d
      have ret := iterate_minimalPeriod (f := f) (x := x)
      rw [hq,laps] at ret
      have ht : IsPeriodicPt T q s := congrArg Prod.snd ret
      rw [←hb,hq]
      exact Nat.mul_dvd_mul_left _ ht.minimalPeriod_dvd
  rw [←pd] at size ⊢
  exact cycle_of_orbit f x v (fun p => edge p.1 p.2) size

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem four_sheet_period (e : Equiv.Perm (Fin 4)) :
    ∃ x : Fin 4, (e : Fin 4 → Fin 4)^[4] x = x := by decide +revert

/-- Four-sheeted graph covers preserve the existence of a dyadic cycle.
The monodromy can be an arbitrary subgroup of S₄. -/
theorem four_sheet_cover {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (fiber : (V × Fin 4) ↪ W)
    (lifts : ∀ ⦃u v⦄, G.Adj u v → ∃ e : Equiv.Perm (Fin 4),
      ∀ s, H.Adj (fiber (u,s)) (fiber (v,e s)))
    {a : ℕ} (ha : 2 ≤ a) (base : cycleGraph (2^a) ⊑ G) :
    ∃ k, a ≤ k ∧ k ≤ a+2 ∧ cycleGraph (2^k) ⊑ H := by
  classical
  obtain ⟨c⟩ := base
  have n : 1 < 2^a := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    omega
  have adj (i : Fin (2^a)) : G.Adj (c i) (c (i+1)) := by
    apply c.toHom.map_rel'
    exact cycleGraph_adj'.mpr (Or.inr (by
      rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt n]))
  choose labels edge using fun i => lifts (adj i)
  let v : (Fin (2^a) × Fin 4) ↪ W :=
    ⟨fun p => fiber (c p.1,p.2), by
      intro p q e
      have pq := fiber.injective e
      exact Prod.ext (c.injective (congrArg Prod.fst pq)) (congrArg (fun z : V × Fin 4 => z.2) pq)⟩
  let T := transport labels 0 (2^a)
  obtain ⟨s,hs⟩ := four_sheet_period T
  have per : IsPeriodicPt (T : Fin 4 → Fin 4) (2^2) s := hs
  obtain ⟨j,hj,horder⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp per.minimalPeriod_dvd
  have size : 2 < 2^a * 2^j := by
    rw [←pow_add]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ a+j by omega)
    omega
  have copy := cycle_of_sheet labels s v edge (2^j) horder size
  exact ⟨a+j,by omega,by omega,by rw [pow_add]; exact copy⟩

/-- Precisely which sheet counts force some orbit of power-of-two length,
regardless of the permutation around the base cycle. -/
theorem sheet_counts (d : ℕ) :
    (∀ e : Equiv.Perm (Fin d), ∃ x k, IsPeriodicPt (e : Fin d → Fin d) (2^k) x) ↔
      d = 1 ∨ d = 2 ∨ d = 4 := by
  have rotate {n : ℕ} (hn : 1 < n) (odd : Odd n) (x : Fin n) (k : ℕ) :
      ¬ IsPeriodicPt (finRotate n) (2^k) x := by
    let _ : NeZero n := ⟨by omega⟩
    have iter (r : ℕ) : (finRotate n : Fin n → Fin n)^[r] x = x + (r : Fin n) := by
      induction r with
      | zero => simp
      | succ r ih => rw [iterate_succ_apply', finRotate_apply, ih]; simp [add_assoc]
    intro ret
    have eq : x + ((2^k : ℕ) : Fin n) = x + 0 := by simpa only [←iter,add_zero] using ret.eq
    have hdiv := Fin.natCast_eq_zero.mp (add_left_cancel eq)
    obtain ⟨j,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
    obtain ⟨l,hl⟩ := odd
    cases j with
    | zero => simp only [pow_zero] at he; omega
    | succ j => rw [pow_succ] at he; omega
  constructor
  · intro good
    by_contra! bad
    by_cases empty : d = 0
    · subst d
      obtain ⟨x,_,_⟩ := good (Equiv.refl _)
      exact Fin.elim0 x
    by_cases odd : Odd d
    · obtain ⟨x,k,h⟩ := good (finRotate d)
      exact rotate (by omega) odd x k h
    let t := d-3
    have eq : 3+t = d := by
      dsimp [t]
      have := Nat.not_odd_iff_even.mp odd
      obtain ⟨r,hr⟩ := this
      omega
    have oddt : Odd t := by
      obtain ⟨r,hr⟩ := Nat.not_odd_iff_even.mp odd
      exact ⟨r-2,by dsimp [t]; omega⟩
    have ht : 1 < t := by
      obtain ⟨r,hr⟩ := Nat.not_odd_iff_even.mp odd
      omega
    let E : Fin 3 ⊕ Fin t ≃ Fin d := finSumFinEquiv.trans (finCongr eq)
    let P := Equiv.sumCongr (finRotate 3) (finRotate t)
    obtain ⟨x,k,h⟩ := good (E.permCongr P)
    have hs : Semiconj E.symm (E.permCongr P) P := fun _ => by simp
    have hx := h.map hs
    cases he : E.symm x with
    | inl y =>
      rw [he] at hx
      have commute : Semiconj (Sum.inl : Fin 3 → Fin 3 ⊕ Fin t) (finRotate 3) P := fun _ => rfl
      have hval := (commute.iterate_right (2^k)) y
      exact rotate (by decide : 1 < 3) (by decide) y k (Sum.inl.inj (hval.trans hx.eq))
    | inr y =>
      rw [he] at hx
      have commute : Semiconj (Sum.inr : Fin t → Fin 3 ⊕ Fin t) (finRotate t) P := fun _ => rfl
      have hval := (commute.iterate_right (2^k)) y
      exact rotate ht oddt y k (Sum.inr.inj (hval.trans hx.eq))
  · rintro (rfl | rfl | rfl) e
    · exact ⟨0,0,Subsingleton.elim _ _⟩
    · have small : ∀ f : Equiv.Perm (Fin 2), ∃ x : Fin 2, (f : Fin 2 → Fin 2)^[2] x = x := by decide
      obtain ⟨x,h⟩ := small e
      exact ⟨x,1,h⟩
    · obtain ⟨x,h⟩ := four_sheet_period e
      exact ⟨x,2,h⟩

end PermutationSheets

end Erdos64VoltageLift

#print axioms Erdos64VoltageLift.cycle_of_voltage
#print axioms Erdos64VoltageLift.dyadic_lift
#print axioms Erdos64VoltageLift.two_group_lift
#print axioms Erdos64VoltageLift.four_sheet_cover
#print axioms Erdos64VoltageLift.sheet_counts
