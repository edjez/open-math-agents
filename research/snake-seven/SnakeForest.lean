import Mathlib

/-! A local upper-bound certificate for ordered induced subgraphs in a four-cube.
A positive obstruction is either a vertex with three included neighbors or a nonempty
set of minimum degree two. Every ordered subset omits a vertex of such an obstruction. -/

namespace SnakeForest

open Finset

/-- Edges of an ordered set join consecutive distinct positions. -/
def Ordered {α : Type} (adj : α → α → Prop) (A : Finset α) : Prop :=
  ∃ position : α → ℕ, Set.InjOn position ↑A ∧
    ∀ x ∈ A, ∀ y ∈ A, adj x y → position x + 1 = position y ∨ position y + 1 = position x

theorem Ordered.subset {α : Type} {adj : α → α → Prop} {A B : Finset α}
    (order : Ordered adj A) (sub : B ⊆ A) : Ordered adj B := by
  obtain ⟨p, inj, step⟩ := order
  exact ⟨p, fun _ a _ b e => inj (sub a) (sub b) e,
    fun x hx y hy edge => step x (sub hx) y (sub hy) edge⟩

abbrev Cell := Fin 16

def adjacent (a b : Cell) : Prop :=
  (a.val ^^^ b.val) = 1 ∨ (a.val ^^^ b.val) = 2 ∨
    (a.val ^^^ b.val) = 4 ∨ (a.val ^^^ b.val) = 8

instance (a b : Cell) : Decidable (adjacent a b) := inferInstanceAs
  (Decidable ((a.val ^^^ b.val) = 1 ∨ (a.val ^^^ b.val) = 2 ∨
    (a.val ^^^ b.val) = 4 ∨ (a.val ^^^ b.val) = 8))

def vertices (mask : ℕ) : Finset Cell := univ.filter (fun i => mask.testBit i.val = true)

def members (mask : ℕ) : List Cell := (List.finRange 16).filter (fun i => mask.testBit i.val)

theorem mem_members {mask : ℕ} {i : Cell} : i ∈ members mask ↔ i ∈ vertices mask := by
  simp [members, vertices]

private def across (i j : Cell) : Cell :=
  ⟨i.val ^^^ j.val, Nat.xor_lt_two_pow (n := 4) i.isLt j.isLt⟩

private def neighbors (i : Cell) : Finset Cell :=
  {across i 1, across i 2, across i 4, across i 8}

private theorem neighbors_eq : ∀ i j : Cell, j ∈ neighbors i ↔ adjacent i j := by
  decide +kernel

def degree (mask : ℕ) (i : Cell) : ℕ :=
  ((neighbors i).filter (fun j => mask.testBit j.val = true)).card

theorem degree_eq (mask : ℕ) (i : Cell) :
    degree mask i = ((vertices mask).filter (adjacent i)).card := by
  unfold degree
  congr 1
  ext j
  simp [vertices, neighbors_eq, and_comm]

theorem degree_le_two {mask : ℕ} (ordered : Ordered adjacent (vertices mask))
    {u : Cell} (hu : u ∈ vertices mask) : degree mask u ≤ 2 := by
  obtain ⟨pos, inj, step⟩ := ordered
  let E := (vertices mask).filter (adjacent u)
  have fits : E.image pos ⊆ {pos u - 1, pos u + 1} := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨mem,edge⟩ := Finset.mem_filter.mp hv
    have move := step u hu v mem edge
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have enough := Finset.card_le_card fits
  rw [Finset.card_image_of_injOn (fun _ a _ b eq => inj
    (Finset.mem_filter.mp a).1 (Finset.mem_filter.mp b).1 eq)] at enough
  have pairBound := Finset.card_insert_le (pos u - 1) ({pos u+1} : Finset ℕ)
  simp only [Finset.card_singleton] at pairBound
  rw [degree_eq]
  exact enough.trans pairBound

theorem has_leaf {mask : ℕ} (ordered : Ordered adjacent (vertices mask))
    (inhabited : (vertices mask).Nonempty) :
    ∃ u ∈ vertices mask, degree mask u ≤ 1 := by
  obtain ⟨pos, inj, step⟩ := ordered
  obtain ⟨u,hu,minimal⟩ := Finset.exists_min_image (vertices mask) pos inhabited
  refine ⟨u,hu,?_⟩
  rw [degree_eq]
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have am := (Finset.mem_filter.mp ha)
  have bm := (Finset.mem_filter.mp hb)
  have ar := step u hu a am.1 am.2
  have br := step u hu b bm.1 bm.2
  have alo := minimal a am.1
  have blo := minimal b bm.1
  exact inj am.1 bm.1 (by omega)

def forbidden (mask : ℕ) : Bool :=
  (members mask).any (fun i => decide (3 ≤ degree mask i)) ||
    (!(members mask).isEmpty && (members mask).all (fun i => decide (2 ≤ degree mask i)))

theorem forbidden_sound {mask : ℕ} (yes : forbidden mask = true) :
    ¬ Ordered adjacent (vertices mask) := by
  intro ordered
  simp only [forbidden,Bool.or_eq_true,Bool.and_eq_true] at yes
  rcases yes with triple | ⟨nonempty,core⟩
  · obtain ⟨u,hu,d⟩ := List.any_eq_true.mp triple
    have upper := degree_le_two ordered (mem_members.mp hu)
    have lower := of_decide_eq_true d
    omega
  · have has : (vertices mask).Nonempty := by
      cases h : members mask with
      | nil => simp [h] at nonempty
      | cons x xs => exact ⟨x, mem_members.mp (h ▸ List.mem_cons_self)⟩
    obtain ⟨u,hu,d⟩ := has_leaf ordered has
    have lower := of_decide_eq_true (List.all_eq_true.mp core u (mem_members.mpr hu))
    omega

def removeBit (mask : ℕ) (v : Cell) : ℕ := mask ^^^ (1 <<< v.val)

private theorem singleBit (j i : ℕ) : ((1 : ℕ) <<< j).testBit i = (j == i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero, beq_iff_eq]
  omega

theorem removeBit_lt {mask : ℕ} {v : Cell} (yes : mask.testBit v.val = true) :
    removeBit mask v < mask := by
  refine Nat.lt_of_testBit v.val ?_ yes ?_
  · rw [removeBit, Nat.testBit_xor, singleBit, yes]
    simp
  · intro j high
    rw [removeBit, Nat.testBit_xor, singleBit, beq_eq_false_iff_ne.mpr (show v.val ≠ j by omega)]
    simp

/-- A zero witness allows the elementary cardinality bound. A positive witness
certifies that every feasible choice is among the masks obtained by a single deletion. -/
def checkEntry (upper witness : ℕ → ℕ) (mask : ℕ) : Bool :=
  let w := witness mask
  if w == 0 then decide ((vertices mask).card ≤ upper mask) else
    forbidden w && (members w).all (fun i =>
      mask.testBit i.val && decide (upper (removeBit mask i) ≤ upper mask))

def ValidTable (upper witness : ℕ → ℕ) : Prop :=
  ∀ mask < 65536, checkEntry upper witness mask = true

theorem table_sound_below {upper witness : ℕ → ℕ} {limit : ℕ}
    (valid : ∀ m < limit, checkEntry upper witness m = true)
    {mask : ℕ} (limited : mask < limit) {A : Finset Cell}
    (sub : A ⊆ vertices mask) (ordered : Ordered adjacent A) :
    A.card ≤ upper mask := by
  induction mask using Nat.strong_induction_on generalizing A with
  | h mask ih =>
    have entry := valid mask limited
    unfold checkEntry at entry
    dsimp only at entry
    split at entry
    · exact (Finset.card_le_card sub).trans (of_decide_eq_true entry)
    · simp only [Bool.and_eq_true] at entry
      have missing : ∃ i ∈ members (witness mask), i ∉ A := by
        by_contra none
        push Not at none
        have contained : vertices (witness mask) ⊆ A := fun _ v => none _ (mem_members.mpr v)
        exact forbidden_sound entry.1 (ordered.subset contained)
      obtain ⟨v,hv,absent⟩ := missing
      have row := List.all_eq_true.mp entry.2 v hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at row
      have smaller := removeBit_lt row.1
      refine (ih _ smaller (smaller.trans limited) ?_ ordered).trans row.2
      intro i hi
      have ne : v.val ≠ i.val := fun e => absent ((Fin.ext e).symm ▸ hi)
      have present : mask.testBit i.val = true := by simpa [vertices] using sub hi
      simp only [vertices, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [removeBit, Nat.testBit_xor, singleBit, beq_eq_false_iff_ne.mpr ne]
      simp [present]

theorem table_sound {upper witness : ℕ → ℕ} (valid : ValidTable upper witness)
    {mask : ℕ} (limited : mask < 65536) {A : Finset Cell}
    (sub : A ⊆ vertices mask) (ordered : Ordered adjacent A) :
    A.card ≤ upper mask := table_sound_below valid limited sub ordered

/-- Table soundness can also use prevalidated witness lists. The numeric
checker then checks only containment and the recurrence on deletions. -/
def checkRecurrence (upper : ℕ → ℕ) (witness : ℕ → List Cell) (mask : ℕ) : Bool :=
  match witness mask with
  | [] => decide ((vertices mask).card ≤ upper mask)
  | u :: us => (u :: us).all (fun i =>
      mask.testBit i.val && decide (upper (removeBit mask i) ≤ upper mask))

theorem members_toFinset (mask : ℕ) : (members mask).toFinset = vertices mask := by
  ext i
  exact List.mem_toFinset.trans mem_members

theorem recurrence_sound_on {upper : ℕ → ℕ} {witness : ℕ → List Cell} {domain : ℕ → Prop}
    (blocked : ∀ mask, witness mask ≠ [] → ¬ Ordered adjacent (witness mask).toFinset)
    (valid : ∀ m, domain m → checkRecurrence upper witness m = true)
    (closed : ∀ m, domain m → ∀ i ∈ witness m, domain (removeBit m i))
    {mask : ℕ} (present : domain mask) {A : Finset Cell}
    (sub : A ⊆ vertices mask) (ordered : Ordered adjacent A) :
    A.card ≤ upper mask := by
  induction mask using Nat.strong_induction_on generalizing A with
  | h mask ih =>
    have entry := valid mask present
    cases w : witness mask with
    | nil =>
      simp only [checkRecurrence,w,decide_eq_true_eq] at entry
      exact (Finset.card_le_card sub).trans entry
    | cons first rest =>
      have nonempty : witness mask ≠ [] := by simp [w]
      have missing : ∃ i ∈ witness mask, i ∉ A := by
        by_contra none
        push Not at none
        exact blocked mask nonempty (ordered.subset (fun _ v => none _ (List.mem_toFinset.mp v)))
      obtain ⟨v,hv,absent⟩ := missing
      simp only [checkRecurrence,w] at entry
      have row := List.all_eq_true.mp entry v (w ▸ hv)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at row
      have smaller := removeBit_lt row.1
      refine (ih _ smaller (closed mask present v hv) ?_ ordered).trans row.2
      intro i hi
      have ne : v.val ≠ i.val := fun e => absent ((Fin.ext e).symm ▸ hi)
      have present : mask.testBit i.val = true := by simpa [vertices] using sub hi
      simp only [vertices, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [removeBit, Nat.testBit_xor, singleBit, beq_eq_false_iff_ne.mpr ne]
      simp [present]


theorem recurrence_sound_below {upper : ℕ → ℕ} {witness : ℕ → List Cell} {limit : ℕ}
    (blocked : ∀ mask, witness mask ≠ [] → ¬ Ordered adjacent (witness mask).toFinset)
    (valid : ∀ m < limit, checkRecurrence upper witness m = true)
    {mask : ℕ} (limited : mask < limit) {A : Finset Cell}
    (sub : A ⊆ vertices mask) (ordered : Ordered adjacent A) :
    A.card ≤ upper mask := by
  apply recurrence_sound_on (domain := fun m => m < limit) blocked valid _ limited sub ordered
  intro m hm i hi
  have entry := valid m hm
  cases w : witness m with
  | nil => simp [w] at hi
  | cons a tail =>
    simp only [checkRecurrence,w] at entry
    have row := List.all_eq_true.mp entry i (w ▸ hi)
    exact (removeBit_lt (Bool.and_eq_true_iff.mp row).1).trans hm

end SnakeForest
