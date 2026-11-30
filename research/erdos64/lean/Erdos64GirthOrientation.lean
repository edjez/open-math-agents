import Mathlib

/-! Half-edge counting for the H7/H15 girth orientation construction. -/
namespace Erdos64GirthOrientation
open Finset

variable {V : Type*}

/-- No two vertices point to one another in a tree directed toward a cycle of length ≥ 3. -/
theorem chosen_injective (p : V → V) (noPair : ∀ x, p (p x) ≠ x) :
    Function.Injective (fun x => s(x, p x)) := by
  intro x y h
  rcases Sym2.eq_iff.mp h with h | ⟨hx, hy⟩
  · exact h.1
  · exact (noPair y (by rw [← hx, hy])).elim

variable [DecidableEq V]

theorem chosen_count [Fintype V] (p : V → V) (noPair : ∀ x, p (p x) ≠ x) :
    (univ.image (fun x => s(x, p x))).card = Fintype.card V := by
  rw [card_image_of_injective _ (chosen_injective p noPair), card_univ]

def arm (p : V → V) (small : Finset V) (x y : V) : ℕ :=
  if p x = y then 1 else if x ∈ small then 2 else 3

def weight (p : V → V) (small : Finset V) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y => arm p small x y + arm p small y x, fun _ _ => Nat.add_comm ..⟩

/-- A small vertex has indegree zero. Its ordinary port cannot face a marked port. -/
theorem chosen_weight (p : V → V) (small : Finset V) (noPair : ∀ x, p (p x) ≠ x)
    (noIncoming : ∀ x, p x ∉ small) (x : V) : weight p small s(x, p x) = 4 := by
  simp [weight, arm, noPair, noIncoming]

/-- Independence of the small cells on this edge leaves an ordinary port of weight three. -/
theorem unchosen_weight (p : V → V) (small : Finset V) (x y : V)
    (hxy : p x ≠ y) (hyx : p y ≠ x) (indep : ¬ (x ∈ small ∧ y ∈ small)) :
    5 ≤ weight p small s(x,y) := by
  by_cases hx : x ∈ small <;> by_cases hy : y ∈ small <;> simp_all [weight, arm]

theorem allLarge_unchosen (p : V → V) (x y : V) (hxy : p x ≠ y) (hyx : p y ≠ x) :
    weight p ∅ s(x,y) = 6 := by simp [weight, arm, hxy, hyx]

/-- The edge set of a base cycle of length at least g. At equality the cycle must
contain an unchosen edge. Its excess is at least one for mixed cells, two for H15. -/
theorem cycle_weight {E : Type*} (c : Finset E) (w : E → ℕ) (g extra : ℕ)
    (girth : g ≤ c.card) (allEdges : ∀ e ∈ c, 4 ≤ w e) (bound : extra ≤ 4)
    (atGirth : c.card = g → ∃ e ∈ c, 4 + extra ≤ w e) :
    4 * g + extra ≤ ∑ e ∈ c, w e := by
  classical
  have base (a : Finset E) (ha : a ⊆ c) : 4 * a.card ≤ ∑ e ∈ a, w e := by
    calc
      _ = ∑ _ ∈ a, (4 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun e he => allEdges e (ha he))
  by_cases h : c.card = g
  · obtain ⟨e, he, hw⟩ := atGirth h
    have lower := base (c.erase e) (erase_subset e c)
    have formula := sum_erase_add c w he
    rw [card_erase_of_mem he] at lower
    have pos := card_pos.mpr ⟨e, he⟩
    omega
  · have lower := base c (fun _ he => he)
    omega

/-- A cycle of minimum base length uses an edge chosen by neither endpoint.
Independence is required only for the edges of the cycle. -/
theorem mixed_cycle (p : V → V) (small : Finset V) (c : Finset (Sym2 V)) (g : ℕ)
    (noPair : ∀ x, p (p x) ≠ x) (noIncoming : ∀ x, p x ∉ small)
    (indep : ∀ x y, s(x,y) ∈ c → ¬ (x ∈ small ∧ y ∈ small))
    (girth : g ≤ c.card)
    (outside : c.card = g → ∃ x y, s(x,y) ∈ c ∧ p x ≠ y ∧ p y ≠ x) :
    4 * g + 1 ≤ ∑ e ∈ c, weight p small e := by
  refine cycle_weight c _ g 1 girth ?_ (by decide) ?_
  · intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      by_cases hx : p x = y
      · subst y
        exact (chosen_weight p small noPair noIncoming x).ge
      by_cases hy : p y = x
      · subst x
        rw [Sym2.eq_swap]
        exact (chosen_weight p small noPair noIncoming y).ge
      exact Nat.le_trans (by decide : 4 ≤ 5) (unchosen_weight p small x y hx hy (indep x y h))
  · intro eq
    obtain ⟨x, y, h, hx, hy⟩ := outside eq
    exact ⟨_, h, unchosen_weight p small x y hx hy (indep x y h)⟩

/-- Counts in the core left after deleting s independent leaves of a spanning tree.
a counts cycle blocks and b counts theta blocks, of orders at least 8 and 11. -/
theorem long_cycle_rank (n s a b : ℕ) (order : 16 ≤ n) (small : 6 * s ≤ n + 4)
    (rank : 2 * (a + 2 * b) + 4 * s = n + 2)
    (vertices : 8 * a + 11 * b ≤ n - s) : False := by omega

theorem mixed_order (n s : ℕ) (hs : s ≤ n) :
    15 * (n - s) + 7 * s = 15 * n - 8 * s := by omega

end Erdos64GirthOrientation
