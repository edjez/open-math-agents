import Mathlib

/-! A maximal packing of disjoint three-vertex windows in a graph of maximum
degree two covers all candidate centers by balls of order at most five. -/

namespace Erdos64HighTriples
open SimpleGraph Finset
open scoped Classical
universe u

/-- Choose centers whose closed neighborhoods are pairwise disjoint. In maximum
degree two, every chosen center excludes at most five possible centers. -/
theorem pack_windows {L : Type u} [Fintype L] [DecidableEq L] (F : SimpleGraph L)
    [DecidableRel F.Adj] (atMostTwo : ∀ x, F.degree x ≤ 2) (C : Finset L) :
    ∃ P ⊆ C, (∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      Disjoint (insert x (F.neighborFinset x)) (insert y (F.neighborFinset y))) ∧
      C.card ≤ 5 * P.card := by
  classical
  let W (x : L) := insert x (F.neighborFinset x)
  let sep (s : Finset L) := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (W x) (W y)
  let choices := C.powerset.filter sep
  have empty : ∅ ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [sep]⟩
  obtain ⟨P,hP,maximal⟩ := exists_max_image choices Finset.card ⟨∅,empty⟩
  have part := mem_powerset.mp (mem_filter.mp hP).1
  have dis := (mem_filter.mp hP).2
  let B (x : L) := W x ∪ (F.neighborFinset x).biUnion (fun y => (F.neighborFinset y).erase x)
  have ball (x : L) : (B x).card ≤ 5 := by
    have size := atMostTwo x
    rw [← card_neighborFinset_eq_degree] at size
    have start : (W x).card ≤ 3 := (card_insert_le ..).trans (by omega)
    have small (y : L) (hy : y ∈ F.neighborFinset x) : ((F.neighborFinset y).erase x).card ≤ 1 := by
      have edge := (F.mem_neighborFinset ..).mp hy
      rw [card_erase_of_mem ((F.mem_neighborFinset ..).mpr edge.symm),card_neighborFinset_eq_degree]
      have := atMostTwo y
      omega
    have bound : ((F.neighborFinset x).biUnion (fun y => (F.neighborFinset y).erase x)).card ≤
        (F.neighborFinset x).card := by
      apply (card_biUnion_le).trans
      calc
        _ ≤ ∑ _ ∈ F.neighborFinset x, 1 := sum_le_sum small
        _ = _ := by simp
    have total := card_union_le (W x) ((F.neighborFinset x).biUnion (fun y => (F.neighborFinset y).erase x))
    change (B x).card ≤ _ at total
    omega
  have touch (x y : L) (join : ¬ Disjoint (W x) (W y)) : y ∈ B x := by
    obtain ⟨w,hx,hy⟩ := not_disjoint_iff.mp join
    rcases mem_insert.mp hx with rfl | near
    · apply mem_union_left
      rcases mem_insert.mp hy with rfl | h
      · exact mem_insert_self ..
      · exact mem_insert_of_mem ((F.mem_neighborFinset ..).mpr ((F.mem_neighborFinset ..).mp h).symm)
    · rcases mem_insert.mp hy with rfl | h
      · exact mem_union_left _ (mem_insert_of_mem near)
      · by_cases eq : y=x
        · exact eq ▸ mem_union_left _ (mem_insert_self ..)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨w,near,mem_erase.mpr
            ⟨eq,(F.mem_neighborFinset ..).mpr ((F.mem_neighborFinset ..).mp h).symm⟩⟩)
  have cover : C ⊆ P.biUnion B := by
    intro y hy
    by_cases hp : y ∈ P
    · exact mem_biUnion.mpr ⟨y,hp,mem_union_left _ (mem_insert_self ..)⟩
    by_contra outside
    have far (x : L) (hx : x ∈ P) : Disjoint (W x) (W y) := by
      by_contra linked
      exact outside (mem_biUnion.mpr ⟨x,hx,touch x y linked⟩)
    have bigger : insert y P ∈ choices := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy part),?_⟩
      intro i hi j hj ne
      by_cases iy : i=y
      · subst i
        exact (far j ((mem_insert.mp hj).resolve_left ne.symm)).symm
      have hip := (mem_insert.mp hi).resolve_left iy
      by_cases jy : j=y
      · subst j; exact far i hip
      · exact dis i hip j ((mem_insert.mp hj).resolve_left jy) ne
    have le := maximal _ bigger
    rw [card_insert_of_notMem hp] at le
    omega
  refine ⟨P,part,dis,(card_le_card cover).trans (card_biUnion_le.trans ?_)⟩
  calc
    _ ≤ ∑ _ ∈ P, 5 := sum_le_sum (fun x _ => ball x)
    _ = _ := by simp [Nat.mul_comm]

end Erdos64HighTriples
