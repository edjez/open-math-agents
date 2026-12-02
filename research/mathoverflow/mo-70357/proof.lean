import OMAStatements.S_mo_70357
import Mathlib

/-!
The exact optimum for two prescribed target sets under a union promise.
The necessity proof removes disjoint matching blocks. The construction
distributes consecutive slots for each element around a cyclic list of bins.
Artem Kaznatcheev posed the question; Gerhard Paseman discussed the
disjoint, equal-size case, and AndrewG179 registered this two-target statement.
-/

namespace TwoTarget

open Finset

/-- Match a common element with itself when possible. Otherwise remove one element
of each target. The resulting block uses exactly one element of each target. -/
private theorem matchedBlock {n : ℕ} (A B : Finset (Fin n))
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ D : Finset (Fin n), (A ∩ D).card = 1 ∧ (B ∩ D).card = 1 := by
  classical
  by_cases h : ∃ x, x ∈ A ∧ x ∈ B
  · obtain ⟨x, hx, hy⟩ := h
    exact ⟨{x}, by simp [hx], by simp [hy]⟩
  · obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    have hba : b ∉ A := fun h' => h ⟨b, h', hb⟩
    have hab : a ∉ B := fun h' => h ⟨a, ha, h'⟩
    have h₁ : A ∩ {a,b} = {a} := by ext x; simp; grind
    have h₂ : B ∩ {a,b} = {b} := by ext x; simp; grind
    exact ⟨{a,b}, by simp [h₁], by simp [h₂]⟩

/-- Removing a matched block preserves coverage of the residual targets and
charges at least one slot in each row that meets the block. -/
private theorem countMatched {n m t : ℕ} (ht : t ≤ m) (k : ℕ)
    (A B : Finset (Fin n)) (S : Fin m → Finset (Fin n))
    (hA : k ≤ A.card) (hB : k ≤ B.card)
    (hc : ∀ I : Finset (Fin m), t ≤ I.card → A ⊆ I.biUnion S ∨ B ⊆ I.biUnion S) :
    k * (m - t + 1) ≤ ∑ i, (S i).card := by
  classical
  induction k generalizing A B S with
  | zero => simp
  | succ k ih =>
    obtain ⟨D, hDA, hDB⟩ := matchedBlock A B
      (card_pos.mp (by omega)) (card_pos.mp (by omega))
    let R := fun i => S i \ D
    have reduced (T : Finset (Fin n)) (I : Finset (Fin m)) (h : T ⊆ I.biUnion S) :
        T \ D ⊆ I.biUnion R := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp (h (mem_sdiff.mp hx).1)
      exact mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hxi, (mem_sdiff.mp hx).2⟩⟩
    have residualBound : k * (m - t + 1) ≤ ∑ i, (R i).card :=
      ih (A \ D) (B \ D) R
        (by have := card_sdiff_add_card_inter A D; omega)
        (by have := card_sdiff_add_card_inter B D; omega)
        (fun I hI => (hc I hI).imp (reduced A I) (reduced B I))
    let hit := fun i => ((S i) ∩ D).Nonempty
    let miss := univ.filter (fun i => ¬ hit i)
    have escapes (T : Finset (Fin n)) (hT : (T ∩ D).card = 1) : ¬ T ⊆ miss.biUnion S := by
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (T ∩ D).card by omega)
      intro h
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp (h (mem_inter.mp hx).1)
      exact (mem_filter.mp hi).2 ⟨x, mem_inter.mpr ⟨hxi, (mem_inter.mp hx).2⟩⟩
    have few : miss.card < t := by
      by_contra! h
      exact (hc miss h).elim (escapes A hDA) (escapes B hDB)
    have many : m - t + 1 ≤ (univ.filter hit).card := by
      have eq := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) hit
      simp only [card_univ, Fintype.card_fin] at eq
      change (univ.filter hit).card + miss.card = m at eq
      omega
    have slots (i : Fin m) : (R i).card + (if hit i then 1 else 0) ≤ (S i).card := by
      have eq := card_sdiff_add_card_inter (S i) D
      change (R i).card + ((S i) ∩ D).card = (S i).card at eq
      by_cases hi : hit i
      · have pos := card_pos.mpr hi
        simp only [if_pos hi]
        omega
      · simp only [if_neg hi, add_zero]
        omega
    calc
      (k + 1) * (m - t + 1) = k * (m - t + 1) + (m - t + 1) := Nat.succ_mul _ _
      _ ≤ (∑ i, (R i).card) + (univ.filter hit).card := Nat.add_le_add residualBound many
      _ = ∑ i, ((R i).card + (if hit i then 1 else 0)) := by
        rw [Finset.sum_add_distrib]
        congr 1
        exact Finset.natCast_card_filter (R := ℕ) hit univ
      _ ≤ ∑ i, (S i).card := sum_le_sum fun i _ => slots i

theorem lower {n m t s : ℕ} (A B : Finset (Fin n)) (S : Fin m → Finset (Fin n))
    (ht : t ≤ m) (hcap : ∀ i, (S i).card ≤ s)
    (hc : ∀ I : Finset (Fin m), t ≤ I.card → A ⊆ I.biUnion S ∨ B ⊆ I.biUnion S) :
    min A.card B.card * (m - t + 1) ≤ m*s := by
  refine (countMatched ht _ A B S (min_le_left _ _) (min_le_right _ _) hc).trans ?_
  simpa using (sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => hcap i))

end TwoTarget

namespace TwoTarget

theorem upper {n m t s : ℕ} (C : Finset (Fin n)) (hm : 0 < m) (ht0 : 0 < t)
    (ht : t ≤ m) (bound : C.card * (m - t + 1) ≤ m * s) :
    ∃ S : Fin m → Finset (Fin n), (∀ i, (S i).card ≤ s) ∧
      ∀ I : Finset (Fin m), t ≤ I.card → C ⊆ I.biUnion S := by
  classical
  let q := m - t + 1
  have hq : 0 < q := by dsimp [q]; omega
  have hqm : q ≤ m := by dsimp [q]; omega
  let e := C.equivFin.symm
  -- Slots numbered row * m + i belong to bin i.
  let piece (i : Fin m) (row : Fin s) : Finset (Fin n) :=
    if h : (row.val * m + i.val) / q < C.card then
      {(e ⟨_, h⟩).val}
    else ∅
  let S (i : Fin m) := (Finset.univ : Finset (Fin s)).biUnion (piece i)
  refine ⟨S, ?_, ?_⟩
  · intro i
    have hcap := Finset.card_biUnion_le_card_mul
      (Finset.univ : Finset (Fin s)) (piece i) 1 (by
        intro row _
        dsimp [piece]
        split <;> simp)
    simpa [S] using hcap
  · intro I hI x hx
    let j : Fin C.card := e.symm ⟨x, hx⟩
    let slot (k : Fin q) := j.val * q + k.val
    let bin (k : Fin q) : Fin m := ⟨slot k % m, Nat.mod_lt _ hm⟩
    have bin_injective : Function.Injective bin := by
      intro k l h
      have hmod : slot k ≡ slot l [MOD m] := congrArg Fin.val h
      have hk : k.val < q := k.isLt
      have hl : l.val < q := l.isLt
      have hkl : slot k < slot l + m := by dsimp [slot]; omega
      have hlk : slot l < slot k + m := by dsimp [slot]; omega
      exact Fin.ext (Nat.add_left_cancel (le_antisymm
        (hmod.le_of_lt_add hkl) (hmod.symm.le_of_lt_add hlk)))
    let J := (Finset.univ : Finset (Fin q)).image bin
    have hJ : J.card = q := by
      simp [J, Finset.card_image_of_injective _ bin_injective]
    have hit : (I ∩ J).Nonempty := by
      by_contra h
      have hdisj : Disjoint I J := (Finset.disjoint_or_nonempty_inter I J).resolve_right h
      have htot : (I ∪ J).card ≤ m := by
        simpa using Finset.card_le_card (Finset.subset_univ (I ∪ J))
      rw [Finset.card_union_of_disjoint hdisj, hJ] at htot
      dsimp [q] at htot
      omega
    obtain ⟨i, hi⟩ := hit
    obtain ⟨hiI, hiJ⟩ := Finset.mem_inter.mp hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hiJ
    have hslot : slot k < (j.val + 1) * q := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_lt_add_left k.isLt _
    have hslotC : slot k < C.card * q :=
      lt_of_lt_of_le hslot (Nat.mul_le_mul_right q j.isLt)
    have hrow : slot k / m < s := by
      apply (Nat.div_lt_iff_lt_mul hm).mpr
      simpa [Nat.mul_comm s m] using lt_of_lt_of_le hslotC bound
    let row : Fin s := ⟨slot k / m, hrow⟩
    have slot_eq : row.val * m + (bin k).val = slot k := Nat.div_add_mod' _ _
    have item_eq : slot k / q = j.val :=
      Nat.div_eq_of_lt_le (Nat.le_add_right _ _) hslot
    apply Finset.mem_biUnion.mpr
    refine ⟨bin k, hiI, Finset.mem_biUnion.mpr ⟨row, Finset.mem_univ _, ?_⟩⟩
    dsimp [piece]
    have hindex_val : (row.val * m + (bin k).val) / q = j.val := by
      rw [slot_eq, item_eq]
    have hindex_lt : (row.val * m + (bin k).val) / q < C.card := hindex_val ▸ j.isLt
    rw [dif_pos hindex_lt]
    have hindex : (⟨_, hindex_lt⟩ : Fin C.card) = j := Fin.ext hindex_val
    have he : e j = ⟨x, hx⟩ := e.apply_symm_apply _
    simp only [Finset.mem_singleton, hindex, he]

end TwoTarget

/- The two finite counting lemmas use the integer threshold directly. -/
theorem OMA.solution : type_of% @OMA.S_mo_70357.main := by
  classical
  intro n m _ hm ε _ heps A B s
  let t := ⌈ε * (m : ℝ)⌉₊
  change (∃ S : Fin m → Finset (Fin n), (∀ i, (S i).card ≤ s) ∧
    ∀ I : Finset (Fin m), ε * (m : ℝ) ≤ (I.card : ℝ) →
      A ⊆ I.biUnion S ∨ B ⊆ I.biUnion S) ↔
    (t = 0 → A = ∅ ∨ B = ∅) ∧ min A.card B.card * (m - t + 1) ≤ m * s
  have le_m : t ≤ m := by
    apply Nat.ceil_le.mpr
    calc
      ε * (m : ℝ) ≤ 1 * m :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ = _ := one_mul _
  constructor
  · rintro ⟨S, hcap, hcover⟩
    have cover (I : Finset (Fin m)) (hi : t ≤ I.card) :=
      hcover I (Nat.ceil_le.mp hi)
    refine ⟨?_, TwoTarget.lower A B S le_m hcap cover⟩
    intro ht
    have h := cover ∅ (by simp [ht])
    simpa using h
  · rintro ⟨empty, bound⟩
    by_cases ht : t = 0
    · refine ⟨fun _ => ∅, by simp, ?_⟩
      intro I _
      rcases empty ht with h | h
      · subst A
        exact Or.inl (Finset.empty_subset _)
      · subst B
        exact Or.inr (Finset.empty_subset _)
    · have htpos : 0 < t := Nat.pos_of_ne_zero ht
      rcases le_total A.card B.card with hab | hba
      · rw [min_eq_left hab] at bound
        obtain ⟨S, hcap, hcover⟩ := TwoTarget.upper A hm htpos le_m bound
        exact ⟨S, hcap, fun I h => Or.inl (hcover I (Nat.ceil_le.mpr h))⟩
      · rw [min_eq_right hba] at bound
        obtain ⟨S, hcap, hcover⟩ := TwoTarget.upper B hm htpos le_m bound
        exact ⟨S, hcap, fun I h => Or.inr (hcover I (Nat.ceil_le.mpr h))⟩
