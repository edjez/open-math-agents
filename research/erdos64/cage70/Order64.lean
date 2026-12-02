import Excess
import QuotientCensus

namespace Cage70
open Finset SimpleGraph Matrix Census

private theorem int_overlap {n : ℕ} (f g : Fin n → Bool) :
    (overlap (List.ofFn f) (List.ofFn g) : ℤ) =
      ∑ i, if f i && g i then 1 else 0 := by
  induction n with
  | zero => simp [overlap]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,Fin.sum_univ_succ]
    unfold overlap
    simp only [List.zipWith_cons_cons,List.count_cons,Nat.cast_add]
    rw [← ih]
    cases f 0 <;> cases g 0 <;> simp [overlap,add_comm]

private theorem self_overlap (r : Row) : overlap r r = r.count true := by
  simp [overlap]

private theorem get_row_bit (B : I → I → Bool) (i j : I) :
    (((rows B)[i.val]?.getD [])[j.val]?.getD false) = B i j := by
  simp only [rows,List.getElem?_ofFn,i.isLt,j.isLt, ↓reduceDIte,Option.getD_some,Fin.eta]

private def fromRook (i : I) : I :=
  (#v[0,1,2,3,4,7,10,13,5,8,11,14,6,9,12,15] : Vector I 16).get i

private def fromShrikhande (i : I) : I :=
  (#v[0,1,9,6,4,2,7,14,12,10,11,13,3,8,15,5] : Vector I 16).get i

private theorem unsigned_classification (B : I → I → Bool)
    (sym : ∀ i j, B i j = B j i) (diag : ∀ i, B i i = false) (canon : Canonical B)
    (deg : ∀ i, (List.ofFn (B i)).count true = 6)
    (common : ∀ i j, i ≠ j → overlap (List.ofFn (B i)) (List.ofFn (B j)) = 2) :
    (∃ e : Equiv.Perm I, ∀ i j, B (e i) (e j) = rook i j) ∨
    (∃ e : Equiv.Perm I, ∀ i j, B (e i) (e j) = shrikhande i j) := by
  have h := List.all_eq_true.mp exhaustive (rows B) (census_complete B sym diag canon deg common)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h|h
  · left
    have inj : Function.Injective fromRook := by decide +kernel
    refine ⟨Equiv.ofBijective _ ((Finite.injective_iff_bijective).1 inj), ?_⟩
    have check : ∀ i j : I, ((table0[(fromRook i).val]?.getD [])[(fromRook j).val]?.getD false)
        = rook i j := by decide +kernel
    intro i j
    change B (fromRook i) (fromRook j) = _
    rw [← get_row_bit B (fromRook i) (fromRook j), h]; exact check i j
  · right
    have inj : Function.Injective fromShrikhande := by decide +kernel
    refine ⟨Equiv.ofBijective _ ((Finite.injective_iff_bijective).1 inj), ?_⟩
    have check : ∀ i j : I, ((table1[(fromShrikhande i).val]?.getD [])[(fromShrikhande j).val]?.getD false)
        = shrikhande i j := by decide +kernel
    intro i j
    change B (fromShrikhande i) (fromShrikhande j) = _
    rw [← get_row_bit B (fromShrikhande i) (fromShrikhande j),h]; exact check i j

private theorem transport_signing (B : I → I → Bool) (S : Matrix I I ℤ)
    (sym : S.IsSymm) (orth : S^2 = 6 • (1 : Matrix I I ℤ)) (supp : Supports B S)
    (p : Equiv.Perm I) (M : I → I → Bool) (h : ∀ i j, B (p i) (p j) = M i j) :
    ∃ T : Matrix I I ℤ, T.IsSymm ∧ Supports M T ∧ T^2 = 6 • (1 : Matrix I I ℤ) := by
  refine ⟨S.submatrix p p,sym.submatrix _,?_,?_⟩
  · intro i j
    simpa only [← h,Matrix.submatrix_apply] using supp (p i) (p j)
  · rw [sq,Matrix.submatrix_mul_equiv S S p p p, ← sq,orth]
    change (6 : ℕ) • (1 : Matrix I I ℤ).submatrix p p = _
    rw [Matrix.submatrix_one_equiv]

/-- The order-32 point graph does not exist. No connectedness or transitivity is needed. -/
theorem no_32_points {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x, G.degree x = 6)
    (uniq : UniqueCommon G) (size : Fintype.card V = 32)
    (tri : ∀ ⦃x y⦄, G.Adj x y → ∃ a, G.Adj x a ∧ G.Adj y a) : False := by
  classical
  obtain ⟨Q,S,qs,ss,qd,entries,q2,s2⟩ := signed_quotient G deg uniq size tri
  let B (i j : I) := decide (Q i j = 1)
  have bs (i j : I) : B i j = B j i := by simp [B, qs.apply i j]
  have supp : Supports B S := by
    intro i j
    rcases entries i j with ⟨e,z⟩ | ⟨e,z⟩ <;> simp [B,e,z]
  obtain ⟨p,canon⟩ := canonical_numbering B
  let C (i j : I) := B (p i) (p j)
  have count (i j : I) : (overlap (List.ofFn (C i)) (List.ofFn (C j)) : ℤ) = (Q^2) (p i) (p j) := by
    rw [int_overlap,sq,Matrix.mul_apply]
    conv_rhs => rw [← Equiv.sum_comp p]
    apply sum_congr rfl
    intro k _
    change (if B (p i) (p k) && B (p j) (p k) then (1 : ℤ) else 0) = Q (p i) (p k) * Q (p k) (p j)
    rw [qs.apply (p j) (p k)]
    rcases entries (p i) (p k) with ⟨a,_⟩|⟨a,_⟩ <;> rcases entries (p j) (p k) with ⟨b,_⟩|⟨b,_⟩ <;>
      simp [B,a,b]
  have cd (i : I) : (List.ofFn (C i)).count true = 6 := by
    have h := count i i
    rw [self_overlap,q2] at h
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,Matrix.of_apply] at h
    norm_num at h
    exact_mod_cast h
  have co (i j : I) (ne : i ≠ j) : overlap (List.ofFn (C i)) (List.ofFn (C j)) = 2 := by
    have h := count i j
    rw [q2] at h
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne (p.injective.ne ne),
      smul_zero,Matrix.of_apply,zero_add] at h
    norm_num at h
    exact_mod_cast h
  have model := unsigned_classification C (fun i j => bs _ _) (by simp [C,B,qd]) canon cd co
  rcases model with ⟨e,he⟩|⟨e,he⟩
  · obtain ⟨T,ts,tc,t2⟩ := transport_signing B S ss s2 supp (e.trans p) rook he
    exact no_signed_rook T ts tc t2
  · obtain ⟨T,ts,tc,t2⟩ := transport_signing B S ss s2 supp (e.trans p) shrikhande he
    exact no_signed_shrikhande T ts tc t2


/-- The 32-by-32 instance of the first incidence-search hypothesis of
PR 181217 is impossible. The column normalization is unnecessary. -/
theorem no_32_incidence (R : Fin 32 → Fin 32 → Bool)
    (rows : ∀ x, (univ.filter (fun z => R x z = true)).card = 3)
    (cols : ∀ z, (univ.filter (fun x => R x z = true)).card = 3)
    (pair : ∀ x y a b, x ≠ y → R x a = true → R y a = true → R x b = true → R y b = true → a = b)
    (square : let linked := fun x y => x ≠ y ∧ ∃ z, R x z = true ∧ R y z = true
       ∀ x y a b, x ≠ y → linked x a → linked y a → linked x b → linked y b → a = b) : False := by
  classical
  let H : SimpleGraph (Fin 32) := {
    Adj := fun x y => x ≠ y ∧ ∃ z, R x z = true ∧ R y z = true
    symm := ⟨fun _ _ ⟨h,z,hx,hy⟩ => ⟨h.symm,z,hy,hx⟩⟩
    loopless := ⟨fun x h => h.1 rfl⟩ }
  -- Point-degree counting follows the construction in PR 181217.
  have deg (x : Fin 32) : H.degree x = 6 := by
    let ls := univ.filter (fun z => R x z = true)
    let pts := fun z => (univ.filter (fun a => R a z = true)).erase x
    have covers : H.neighborFinset x = ls.biUnion pts := by
      ext y
      simp only [mem_neighborFinset, mem_biUnion, ls, pts, mem_filter, mem_univ, true_and, mem_erase]
      change (x ≠ y ∧ ∃ z, R x z = true ∧ R y z = true) ↔ _
      grind
    have disj : (ls : Set (Fin 32)).PairwiseDisjoint pts := by
      intro a ha b hb ab
      apply Finset.disjoint_left.mpr
      intro y ya yb
      have ya' := mem_erase.mp ya
      have yb' := mem_erase.mp yb
      exact ab (pair x y a b (Ne.symm ya'.1) (mem_filter.mp ha).2
        (mem_filter.mp ya'.2).2 (mem_filter.mp hb).2 (mem_filter.mp yb'.2).2)
    rw [← card_neighborFinset_eq_degree, covers, card_biUnion disj]
    calc
      _ = ∑ _z ∈ ls, 2 := by
        apply sum_congr rfl
        intro z hz
        dsimp only [pts]
        rw [card_erase_of_mem (show x ∈ univ.filter (fun a => R a z = true) from
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩), cols z]
      _ = 6 := by simp [ls, rows]

  apply no_32_points H deg (fun _ _ _ _ => square _ _ _ _) (by decide)
  rintro x y ⟨xy,z,hx,hy⟩
  let line := univ.filter fun a => R a z = true
  have large : ¬ line ⊆ {x,y} := by
    intro h
    have size := Finset.card_le_card h
    have two : ({x,y} : Finset (Fin 32)).card = 2 := by simp [xy]
    rw [two,show line.card = 3 from cols z] at size
    omega
  obtain ⟨a,ha,out⟩ := Finset.not_subset.mp large
  have az := (Finset.mem_filter.mp ha).2
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at out
  exact ⟨a,⟨Ne.symm out.1,z,hx,az⟩,⟨Ne.symm out.2,z,hy,az⟩⟩

#print axioms no_32_incidence
end Cage70
