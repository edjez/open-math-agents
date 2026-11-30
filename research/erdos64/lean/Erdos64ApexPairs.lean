import Erdos64MixedMarks
import Erdos64HighVertices

/-!
# Simultaneously exempting the apex and one other receiver

If no supplier meets both exceptional receivers, identify the two labels
before selecting pairs. Every supplier's neighborhood is still injected.
Splitting the labels after selection preserves each ordinary selected degree.
-/

namespace Erdos64ApexPairs
open Finset SimpleGraph
open scoped Classical
universe u

theorem select_away_from_two {L R : Type u} [Fintype L] [Fintype R]
    (N : R → Finset L) (D : Finset R) (u v : L) (distinct : u ≠ v)
    (apart : ∀ r, u ∈ N r → v ∉ N r)
    (minimum : ∀ r, 2 ≤ (N r).card) (ordinary : ∀ r ∉ D, 3 ≤ (N r).card)
    (budget : 2 * Fintype.card L + D.card < 2 * Fintype.card R + 4) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ N r) ∧ (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l, l ≠ u → l ≠ v → let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  let A := {x : L // x ≠ u}
  let : DecidableEq A := Classical.decEq _
  let mark : A := ⟨v, distinct.symm⟩
  let f (l : L) : A := if h : l = u then mark else ⟨l,h⟩
  have injOn (r : R) : Set.InjOn f (N r : Set L) := by
    intro x hx y hy eq
    by_cases xu : x = u <;> by_cases yu : y = u
    · exact xu.trans yu.symm
    · have e : v = y := by simpa [f,xu,yu,mark] using congrArg Subtype.val eq
      exact (apart r (xu ▸ hx) (e ▸ hy)).elim
    · have e : x = v := by simpa [f,xu,yu,mark] using congrArg Subtype.val eq
      exact (apart r (yu ▸ hy) (e ▸ hx)).elim
    · simpa [f,xu,yu] using congrArg Subtype.val eq
  let edges (r : R) := (N r).image f
  have size (r : R) : (edges r).card = (N r).card := card_image_of_injOn (injOn r)
  have ca : Fintype.card A = Fintype.card L - 1 := by
    change Fintype.card {x : L // ¬x = u} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have pos : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨u⟩
  obtain ⟨P, used, allow, shape, degrees⟩ := Erdos64MixedMarks.select_weighted_pairs
    edges D mark (fun r => size r ▸ minimum r) (fun r hr => size r ▸ ordinary r hr) (by omega)
  let pairs (r : R) := (N r).filter (fun l => f l ∈ P r)
  have card (r : R) : (pairs r).card = (P r).card := by
    apply card_bij (fun l _ => f l)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun x hx y hy e => injOn r (mem_filter.mp hx).1 (mem_filter.mp hy).1 e
    · intro y hy
      obtain ⟨x, hx, e⟩ := mem_image.mp (allow r hy)
      exact ⟨x, mem_filter.mpr ⟨hx, e ▸ hy⟩,e⟩
  refine ⟨pairs, ?_, fun r => filter_subset _ _, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := used
    exact ⟨r, card_pos.mp ((card r).symm ▸ card_pos.mpr hr)⟩
  · exact fun r hr => (card r).trans (shape r (card_pos.mp (card r ▸ card_pos.mpr hr)))
  · intro l lu lv
    have notMark : f l ≠ mark := fun eq => lv (by simpa [f,lu,mark] using congrArg Subtype.val eq)
    have unique {x : L} (eq : f x = f l) : x = l := by
      by_cases xu : x = u
      · exact (notMark (eq.symm.trans (by simp [f,xu]))).elim
      · simpa [f,xu,lu] using congrArg Subtype.val eq
    have sets : univ.filter (fun r => l ∈ pairs r) = univ.filter (fun r => f l ∈ P r) := by
      ext r
      simp only [pairs, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro h
      obtain ⟨x, hx, e⟩ := mem_image.mp (allow r h)
      exact unique e ▸ hx
    rw [sets]
    exact degrees _ notMark

/-- At most one common supplier can join two fixed receivers in a square-free graph.
Removing one incidence there forbids an edge directly between the two exceptions. -/
theorem shielded_pairs {V L R : Type u} [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V)
    (N : R → Finset L) (inc : ∀ r l, l ∈ N r → G.Adj (front l) (back r))
    (minimum : ∀ r, 3 ≤ (N r).card) (balance : Fintype.card L ≤ Fintype.card R + 1)
    (u v : L) (different : u ≠ v) (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ N r) ∧ (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      (∀ r, u ∈ pairs r → v ∉ pairs r) ∧
      ∀ l, l ≠ u → l ≠ v → let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  let D := univ.filter (fun r => u ∈ N r ∧ v ∈ N r)
  have atMost : D.card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr q hq
    by_contra rq
    obtain ⟨ur,vr⟩ := (mem_filter.mp hr).2
    obtain ⟨uq,vq⟩ := (mem_filter.mp hq).2
    exact no4 (Erdos64HighVertices.square_of_four (inc r u ur) (inc r v vr).symm (inc q v vq)
      (inc q u uq).symm (fun h => different (front.injective h)) (fun h => rq (back.injective h)))
  let kept (r : R) := if r ∈ D then (N r).erase u else N r
  have subset (r : R) : kept r ⊆ N r := by
    by_cases h : r ∈ D
    · simpa only [kept, if_pos h] using erase_subset u (N r)
    · simp [kept,h]
  have allowed (r : R) (hu : u ∈ kept r) (hv : v ∈ kept r) : False := by
    have hr : r ∈ D := mem_filter.mpr ⟨mem_univ _,subset r hu,subset r hv⟩
    simp [kept,hr] at hu
  have two (r : R) : 2 ≤ (kept r).card := by
    by_cases h : r ∈ D
    · simp only [kept,if_pos h,card_erase_of_mem (mem_filter.mp h).2.1]
      have := minimum r
      omega
    · simpa [kept,h] using (by decide : 2 ≤ 3).trans (minimum r)
  obtain ⟨pairs, ne, sub, shape, degrees⟩ := select_away_from_two kept D u v different allowed
    two (fun r hr => by simpa [kept,hr] using minimum r) (by omega)
  exact ⟨pairs, ne, fun r => (sub r).trans (subset r), shape,
    fun r hu hv => allowed r (sub r hu) (sub r hv), degrees⟩

end Erdos64ApexPairs
