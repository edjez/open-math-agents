import PathAssignment
import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1

namespace SnakeSAT
open Finset SimpleGraph SnakeInBox symmDiff

theorem cubeAdj {d : ℕ} {x y : Finset (Fin d)} :
    (Hypercube d).Adj x y ↔ (x ∆ y).card = 1 := by
  rw [Hypercube,fromRel_adj,symmDiff_comm y x,or_self]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp at h

def transform {d : ℕ} (e : Equiv.Perm (Fin d)) (origin v : Finset (Fin d)) :=
  (v ∆ origin).map e.toEmbedding

theorem transform_injective {d : ℕ} (e : Equiv.Perm (Fin d)) (o : Finset (Fin d)) :
    Function.Injective (transform e o) := by
  intro x y h
  have he : x ∆ o = y ∆ o := Finset.map_injective _ h
  simpa using congrArg (fun w => w ∆ o) he

theorem transform_adj {d : ℕ} (e : Equiv.Perm (Fin d)) (o x y : Finset (Fin d)) :
    (Hypercube d).Adj (transform e o x) (transform e o y) ↔ (Hypercube d).Adj x y := by
  rw [cubeAdj,cubeAdj]
  have hm (a b : Finset (Fin d)) :
      (a ∆ b).map e.toEmbedding = a.map e.toEmbedding ∆ b.map e.toEmbedding := by
    simp only [Finset.symmDiff_def, Finset.map_union, Finset.map_sdiff]
  rw [transform,transform,← hm,card_map]
  rw [← symmDiff_assoc, symmDiff_right_comm x o y, symmDiff_symmDiff_cancel_right]

def Trace.transform {d n : ℕ} (t : Trace (Hypercube d) n) (e : Equiv.Perm (Fin d))
    (o : Finset (Fin d)) : Trace (Hypercube d) n where
  vertex i := SnakeSAT.transform e o (t.vertex i)
  inj := (transform_injective e o).comp t.inj
  adjacent i j := (transform_adj e o _ _).trans (t.adjacent i j)

def Trace.reverse {V : Type} {G : SimpleGraph V} {n : ℕ} (t : Trace G n) : Trace G n where
  vertex i := t.vertex i.rev
  inj := t.inj.comp Fin.rev_injective
  adjacent := by
    intro i j
    rw [t.adjacent]
    simp only [Fin.val_rev]
    have := i.isLt
    have := j.isLt
    omega

private theorem toggle {α : Type} [DecidableEq α] (s : Finset α) (a : α) :
    (s ∆ {a}).card % 2 ≠ s.card % 2 := by
  by_cases h : a ∈ s
  · have hs : s ∆ {a} = s.erase a := by
      ext x
      by_cases hx : x = a <;> simp_all [Finset.mem_symmDiff]
    rw [hs, card_erase_of_mem h]
    have : 0 < s.card := Finset.card_pos.mpr ⟨a,h⟩
    omega
  · have hs : s ∆ {a} = insert a s := by
      ext x
      by_cases hx : x = a <;> simp_all [Finset.mem_symmDiff]
    rw [hs, card_insert_of_notMem h]
    omega

theorem adjacent_changes_parity {d : ℕ} {x y : Finset (Fin d)}
    (h : (Hypercube d).Adj x y) (o : Finset (Fin d)) :
    (x ∆ o).card % 2 ≠ (y ∆ o).card % 2 := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (cubeAdj.mp h)
  have hy : y = x ∆ {a} := by rw [← ha,symmDiff_symmDiff_cancel_left]
  rw [hy,symmDiff_right_comm]
  exact Ne.symm (toggle _ _)

theorem Trace.hamming_parity {d n : ℕ} (t : Trace (Hypercube d) n) (i : Fin (n+1)) :
    (t.vertex i ∆ t.vertex 0).card % 2 = i.val % 2 := by
  have aux (k : ℕ) (hk : k < n+1) :
      (t.vertex ⟨k,hk⟩ ∆ t.vertex 0).card % 2 = k%2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < n+1 := by omega
      have edge := (t.adjacent ⟨k,hk'⟩ ⟨k+1,hk⟩).2 (Or.inl rfl)
      have diff := adjacent_changes_parity edge (t.vertex 0)
      rw [ih hk'] at diff
      omega
  exact aux i.val i.isLt

theorem Trace.color_card {d : ℕ} (t : Trace (Hypercube d) 45) (color : Fin 2) :
    (t.selected.filter fun v => (v ∆ t.vertex 0).card % 2 = color.val).card = 23 := by
  have h : (t.selected.filter fun v => (v ∆ t.vertex 0).card % 2 = color.val) =
      (Finset.univ.filter fun i : Fin 46 => i.val % 2 = color.val).image t.vertex := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,Trace.mem_selected]
    constructor
    · rintro ⟨⟨i,rfl⟩,hc⟩
      exact ⟨i, (t.hamming_parity i).symm.trans hc, rfl⟩
    · rintro ⟨i,hc,rfl⟩
      exact ⟨⟨i,rfl⟩, (t.hamming_parity i).trans hc⟩
  rw [h, Finset.card_image_of_injective _ t.inj]
  have chk : ∀ c : Fin 2, (Finset.univ.filter fun i : Fin 46 => i.val%2=c.val).card = 23 := by
    decide +kernel
  exact chk color

/-- Forward and backward clauses of one clipped cardinality-totalizer merge. -/
theorem totalizer_merge (ma mb a b cap i j : ℕ) (ha : a ≤ ma) (hb : b ≤ mb)
    (hi : i ≤ min ma cap) (hj : j ≤ min mb cap) :
    (i ≤ a → j ≤ b → i+j ≤ a+b) ∧
    (i+j < min (ma+mb) cap → i+j < a+b →
      (i < min ma cap ∧ i < a) ∨ (j < min mb cap ∧ j < b)) := by
  omega

#print axioms Trace.transform
#print axioms Trace.reverse
#print axioms Trace.color_card
#print axioms totalizer_merge
end SnakeSAT
