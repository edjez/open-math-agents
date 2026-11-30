import KashyapNetwork
import Mathlib

/-! Transport from a multiset partition to the vertex map of a finite network. -/

namespace Kashyap.Incidence

open scoped BigOperators

/-- The distinct members of a multiset, with the finite type supplied by Mathlib. -/
abbrev Members {E : Type*} (m : Multiset E) := {e : E // e ∈ m}

variable {E : Type*} {T : Multiset (Multiset E)} {U : Multiset E}

theorem mem_total {v : Multiset E} (hTU : T.sum = U) (hv : v ∈ T) {e : E}
    (he : e ∈ v) : e ∈ U := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons]
  exact Multiset.mem_add.mpr (Or.inl he)

private theorem exists_block {e : E} (he : e ∈ T.sum) : ∃ v ∈ T, e ∈ v := by
  induction T using Multiset.induction_on with
  | empty => simp at he
  | cons v T ih =>
    rcases Multiset.mem_add.mp (Multiset.sum_cons v T ▸ he) with hv | ht
    · exact ⟨v, Multiset.mem_cons_self _ _, hv⟩
    · obtain ⟨w, hw, hew⟩ := ih ht
      exact ⟨w, Multiset.mem_cons_of_mem hw, hew⟩

private theorem eq_block_of_mem {v w : Multiset E} {e : E} (hTU : T.sum = U)
    (hU : U.Nodup) (hv : v ∈ T) (hw : w ∈ T) (hev : e ∈ v) (hew : e ∈ w) : v = w := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons] at hU
  rcases Multiset.mem_cons.mp hw with rfl | hw
  · rfl
  · exact (Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hU) hev
      (mem_total rfl hw hew)).elim

theorem block_nodup {v : Multiset E} (hTU : T.sum = U) (hU : U.Nodup) (hv : v ∈ T) :
    v.Nodup := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons] at hU
  exact (Multiset.nodup_add.mp hU).1

theorem blocks_nodup (hTU : T.sum = U) (hU : U.Nodup)
    (hNonempty : ∀ v ∈ T, v ≠ 0) : T.Nodup := by
  subst U
  induction T using Multiset.induction_on with
  | empty => exact Multiset.nodup_zero
  | cons v T ih =>
    rw [Multiset.sum_cons] at hU
    obtain ⟨_, hT, hDisjoint⟩ := Multiset.nodup_add.mp hU
    refine Multiset.nodup_cons.mpr ⟨?_, ih (fun w hw =>
      hNonempty w (Multiset.mem_cons_of_mem hw)) hT⟩
    intro hv
    obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero
      (hNonempty v (Multiset.mem_cons_self _ _))
    exact Multiset.disjoint_left.mp hDisjoint he (mem_total rfl hv he)

/-- Send an edge to a block containing it. A duplicate-free total makes the block unique. -/
noncomputable def endpoint (hTU : T.sum = U) (e : Members U) : Members T :=
  let hex := exists_block (show e.val ∈ T.sum from hTU.symm ▸ e.property)
  ⟨hex.choose, hex.choose_spec.1⟩

theorem mem_endpoint (hTU : T.sum = U) (e : Members U) :
    e.val ∈ (endpoint hTU e).val :=
  (exists_block (show e.val ∈ T.sum from hTU.symm ▸ e.property)).choose_spec.2

theorem mem_iff_endpoint_eq (hTU : T.sum = U) (hU : U.Nodup) (e : Members U)
    (v : Members T) : e.val ∈ v.val ↔ endpoint hTU e = v := by
  constructor
  · intro he
    exact Subtype.ext (eq_block_of_mem hTU hU (endpoint hTU e).property v.property
      (mem_endpoint hTU e) he)
  · rintro rfl
    exact mem_endpoint hTU e

/-- Forgetting the ambient edge subtype identifies each fiber with the members of its block. -/
def fiberEquiv (hTU : T.sum = U) (hU : U.Nodup) (v : Members T) :
    Network.Fiber (endpoint hTU) v ≃ Members v.val where
  toFun e := ⟨e.val.val, (mem_iff_endpoint_eq hTU hU e.val v).mpr e.property⟩
  invFun e :=
    let edge : Members U := ⟨e.val, mem_total hTU v.property e.property⟩
    ⟨edge, (mem_iff_endpoint_eq hTU hU edge v).mp e.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

variable [DecidableEq E]

theorem members_card (m : Multiset E) (hm : m.Nodup) : Fintype.card (Members m) = m.card :=
  Fintype.card_of_subtype (p := fun e => e ∈ m) ⟨m, hm⟩ fun _ => Iff.rfl

theorem members_prod {A : Type*} [CommMonoid A] (m : Multiset E) (hm : m.Nodup)
    (f : E → A) : (∏ i : Members m, f i.val) = (m.map f).prod := by
  rw [Finset.prod_mem_multiset m (fun i => f i.val) f (fun _ => rfl),
    ← Multiset.toFinset_eq hm]
  rfl

theorem members_sum {A : Type*} [AddCommMonoid A] (m : Multiset E) (hm : m.Nodup)
    (f : E → A) : (∑ i : Members m, f i.val) = (m.map f).sum := by
  rw [Finset.sum_mem_multiset m (fun i => f i.val) f (fun _ => rfl),
    ← Multiset.toFinset_eq hm]
  rfl

theorem fiber_sum {A : Type*} [AddCommMonoid A] (hTU : T.sum = U) (hU : U.Nodup)
    (v : Members T) (f : E → A) :
    (∑ i : Network.Fiber (endpoint hTU) v, f i.val.val) = (v.val.map f).sum := by
  rw [← members_sum v.val (block_nodup hTU hU v.property) f]
  exact Fintype.sum_equiv (fiberEquiv hTU hU v) _ _ (fun _ => rfl)

theorem fiber_card (hTU : T.sum = U) (hU : U.Nodup) (v : Members T) :
    Fintype.card (Network.Fiber (endpoint hTU) v) = v.val.card :=
  (Fintype.card_congr (fiberEquiv hTU hU v)).trans
    (members_card _ (block_nodup hTU hU v.property))

theorem vertex_card (hTU : T.sum = U) (hU : U.Nodup) (hNonempty : ∀ v ∈ T, v ≠ 0) :
    Fintype.card (Members T) = T.card :=
  members_card _ (blocks_nodup hTU hU hNonempty)

end Kashyap.Incidence
