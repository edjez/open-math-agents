import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @edjez

/-
# Selecting pairs by polynomial parity

Each right vertex carrying a triple has two binary variables. The three
incidences use the values x, y, and x + y. A quadratic polynomial at a left
vertex rules out selected degree one or two. Chevalley–Warning gives a
nonzero assignment when the number of constrained left vertices is
less than the number of right triples.
-/

namespace Erdos64Polynomial

open Finset MvPolynomial
open scoped Classical

private def forms (x y : ZMod 2) (i : Fin 3) : ZMod 2 :=
  if i = 0 then x else if i = 1 then y else x + y

private def edgeValue {R : Type*} (w : R × Fin 2 → ZMod 2) (e : R × Fin 3) : ZMod 2 :=
  forms (w (e.1, 0)) (w (e.1, 1)) e.2

private noncomputable def edgePoly {R : Type*} (e : R × Fin 3) : MvPolynomial (R × Fin 2) (ZMod 2) :=
  if e.2 = 0 then X (e.1, 0) else if e.2 = 1 then X (e.1, 1) else X (e.1, 0) + X (e.1, 1)

private theorem edge_degree {R : Type*} (e : R × Fin 3) : (edgePoly e).totalDegree ≤ 1 := by
  unfold edgePoly
  split_ifs
  · simp
  · simp
  · exact (totalDegree_add _ _).trans (by simp)

private theorem eval_edge {R : Type*} (w : R × Fin 2 → ZMod 2) (e : R × Fin 3) :
    eval w (edgePoly e) = edgeValue w e := by
  unfold edgePoly edgeValue forms
  split_ifs <;> simp

private noncomputable def badTest {R : Type*} (U : Finset (R × Fin 3)) :
    MvPolynomial (R × Fin 2) (ZMod 2) :=
  (∑ e ∈ U, edgePoly e) + ∑ T ∈ U.powersetCard 2, ∏ e ∈ T, edgePoly e

private theorem test_degree {R : Type*} (U : Finset (R × Fin 3)) : (badTest U).totalDegree ≤ 2 := by
  classical
  have hLinear : (∑ e ∈ U, edgePoly e).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le (fun e _ => edge_degree e)
  have hQuadratic : (∑ T ∈ U.powersetCard 2, ∏ e ∈ T, edgePoly e).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro T hT
    calc
      _ ≤ ∑ e ∈ T, (edgePoly e).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _e ∈ T, (1 : ℕ) := sum_le_sum (fun e _ => edge_degree e)
      _ = 2 := by simp [(mem_powersetCard.mp hT).2]
  exact (totalDegree_add _ _).trans (max_le (hLinear.trans (by decide)) hQuadratic)

private theorem eq_one_of_ne_zero (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  fin_cases x <;> first | contradiction | rfl

private theorem eval_test {R : Type*} (U : Finset (R × Fin 3)) (w : R × Fin 2 → ZMod 2) :
    let S := U.filter (fun e => edgeValue w e ≠ 0)
    eval w (badTest U) = (S.card : ZMod 2) + ((S.card.choose 2 : ℕ) : ZMod 2) := by
  classical
  intro S
  simp only [badTest, map_add, map_sum, map_prod, eval_edge]
  congr 1
  · calc
      _ = ∑ e ∈ U, if edgeValue w e ≠ 0 then (1 : ZMod 2) else 0 := by
        apply sum_congr rfl
        intro e _
        by_cases h : edgeValue w e = 0
        · simp [h]
        · simp [eq_one_of_ne_zero _ h]
      _ = _ := sum_boole _ _
  · have prod_indicator (T : Finset (R × Fin 3)) (hT : T ⊆ U) :
        (∏ e ∈ T, edgeValue w e) = if T ⊆ S then 1 else 0 := by
      by_cases h : T ⊆ S
      · rw [if_pos h]
        exact prod_eq_one (fun e he => eq_one_of_ne_zero _ (mem_filter.mp (h he)).2)
      · rw [if_neg h]
        obtain ⟨e, he, notS⟩ := Finset.not_subset.mp h
        have hz : edgeValue w e = 0 := by
          by_contra! hn
          exact notS (mem_filter.mpr ⟨hT he, hn⟩)
        exact prod_eq_zero he hz
    calc
      _ = ∑ T ∈ U.powersetCard 2, if T ⊆ S then (1 : ZMod 2) else 0 := by
        apply sum_congr rfl
        intro T hT
        exact prod_indicator T (mem_powersetCard.mp hT).1
      _ = (((U.powersetCard 2).filter (fun T => T ⊆ S)).card : ZMod 2) := sum_boole _ _
      _ = _ := by
        have hSet : (U.powersetCard 2).filter (fun T => T ⊆ S) = S.powersetCard 2 := by
          ext T
          simp only [mem_filter, mem_powersetCard]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (filter_subset _ _), h.2⟩, h.1⟩⟩
        rw [hSet, card_powersetCard]

private theorem right_support (x y : ZMod 2) :
    ((univ : Finset (Fin 3)).filter fun i => forms x y i ≠ 0).card =
      if x = 0 ∧ y = 0 then 0 else 2 := by
  decide +revert

private theorem exists_assignment {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (T : Finset L) (strict : T.card < Fintype.card R) :
    ∃ w : R × Fin 2 → ZMod 2, w ≠ 0 ∧ ∀ l ∈ T,
      eval w (badTest (univ.filter (fun e : R × Fin 3 => triples e.1 e.2 = l))) = 0 := by
  classical
  let U (l : L) : Finset (R × Fin 3) := univ.filter (fun e => triples e.1 e.2 = l)
  let test (l : L) := badTest (U l)
  have smaller : (∑ l ∈ T, (test l).totalDegree) < Fintype.card (R × Fin 2) := by
    calc
      _ ≤ ∑ _l ∈ T, (2 : ℕ) := sum_le_sum (fun l _ => test_degree (U l))
      _ < _ := by
        rw [sum_const, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
        change T.card * 2 < Fintype.card R * 2
        omega
  have even := char_dvd_card_solutions_of_sum_lt (s := T) (f := test) 2 smaller
  let Sol := {w : R × Fin 2 → ZMod 2 // ∀ l ∈ T, eval w (test l) = 0}
  let zero : Sol := ⟨0, by
    intro l _
    have he (e : R × Fin 3) : edgeValue (0 : R × Fin 2 → ZMod 2) e = 0 := by
      unfold edgeValue forms
      split_ifs <;> simp
    simpa [test, he] using (eval_test (U l) (0 : R × Fin 2 → ZMod 2))⟩
  have many : 1 < Fintype.card Sol := by
    have pos : 0 < Fintype.card Sol := Fintype.card_pos_iff.mpr ⟨zero⟩
    obtain ⟨k, hk⟩ := even
    simp only [← Nat.card_eq_fintype_card] at hk pos ⊢
    change Nat.card Sol = 2 * k at hk
    omega
  let : Nontrivial Sol := Fintype.one_lt_card_iff_nontrivial.mp many
  obtain ⟨s, different⟩ := exists_ne zero
  exact ⟨s.val, fun h => different (Subtype.ext h),
    fun l hl => s.property l hl⟩

private theorem degree_zero_or_at_least_three (d : ℕ)
    (heval : (d : ZMod 2) + ((d.choose 2 : ℕ) : ZMod 2) = 0) : d = 0 ∨ 3 ≤ d := by
  by_contra! bad
  have small : d = 1 ∨ d = 2 := by omega
  rcases small with h | h
  · subst d
    exact (by decide : (↑(1 : ℕ) : ZMod 2) + ↑((1 : ℕ).choose 2) ≠ 0) heval
  · subst d
    exact (by decide : (↑(2 : ℕ) : ZMod 2) + ↑((2 : ℕ).choose 2) ≠ 0) heval

/-- Select pairs from the right triples, requiring selected degree zero or at
least three at each member of a strictly smaller constrained left set. -/
theorem exists_even_pairs_on {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (T : Finset L) (strict : T.card < Fintype.card R) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ univ.image (triples r)) ∧
      (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l ∈ T, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  let U (l : L) : Finset (R × Fin 3) := univ.filter (fun e => triples e.1 e.2 = l)
  obtain ⟨w, wne, roots⟩ := exists_assignment triples T strict
  let active (r : R) : Finset (Fin 3) := univ.filter (fun i => edgeValue w (r, i) ≠ 0)
  let pairs (r : R) := (active r).image (triples r)
  have size (r : R) : (pairs r).card = if w (r, 0) = 0 ∧ w (r, 1) = 0 then 0 else 2 := by
    rw [show pairs r = (active r).image (triples r) from rfl, card_image_of_injective _ (triples r).injective]
    exact right_support _ _
  have somePair : ∃ r, (pairs r).Nonempty := by
    by_contra! no
    apply wne
    funext x
    obtain ⟨r, i⟩ := x
    have count : (pairs r).card = 0 := card_eq_zero.mpr (no r)
    rw [size] at count
    split_ifs at count with h
    · fin_cases i <;> first | exact h.1 | exact h.2
  refine ⟨pairs, somePair, ?_, ?_, ?_⟩
  · intro r
    exact image_subset_image (subset_univ _)
  · intro r h
    have positive := card_pos.mpr h
    rw [size] at positive ⊢
    split_ifs at positive ⊢ <;> omega
  · intro l hl
    let S := (U l).filter (fun e => edgeValue w e ≠ 0)
    have rel (r : R) : l ∈ pairs r ↔ ∃ i : Fin 3, edgeValue w (r, i) ≠ 0 ∧ triples r i = l := by
      simp [pairs, active]
    have hCard : S.card = (univ.filter (fun r => l ∈ pairs r)).card := by
      refine card_bij (fun e _ => e.1) ?_ ?_ ?_
      · rintro ⟨r, i⟩ h
        have h' := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_univ _, (rel r).mpr ⟨i, h'.2, (mem_filter.mp h'.1).2⟩⟩
      · rintro ⟨r, i⟩ hi ⟨r', j⟩ hj eq
        change r = r' at eq
        subst r'
        congr 1
        apply (triples r).injective
        exact ((mem_filter.mp (mem_filter.mp hi).1).2).trans ((mem_filter.mp (mem_filter.mp hj).1).2).symm
      · intro r hr
        obtain ⟨i, hv, ht⟩ := (rel r).mp (mem_filter.mp hr).2
        exact ⟨(r, i), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ht⟩, hv⟩, rfl⟩
    have root : eval w (badTest (U l)) = 0 := roots l hl
    have hEval := eval_test (U l) w
    change eval w (badTest (U l)) = (S.card : ZMod 2) + ((S.card.choose 2 : ℕ) : ZMod 2) at hEval
    rw [root, hCard] at hEval
    exact degree_zero_or_at_least_three _ hEval.symm

/-- At equal color-class sizes, at most one left vertex needs exemption. -/
theorem exists_even_pairs_away_from {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (a : L) (balance : Fintype.card L ≤ Fintype.card R) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ univ.image (triples r)) ∧
      (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  have smaller : ((univ : Finset L).erase a).card < Fintype.card R := by
    rw [card_erase_of_mem (mem_univ a), card_univ]
    have pos : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  obtain ⟨pairs, nonempty, subset, size, degree⟩ := exists_even_pairs_on triples _ smaller
  exact ⟨pairs, nonempty, subset, size, fun l h => degree l (mem_erase.mpr ⟨h, mem_univ _⟩)⟩

/-- With strictly more right triples, all used left vertices have degree at
least three. -/
theorem exists_even_pairs {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (strict : Fintype.card L < Fintype.card R) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ univ.image (triples r)) ∧
      (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  obtain ⟨pairs, nonempty, subset, size, degree⟩ :=
    exists_even_pairs_on triples univ (card_univ.trans_lt strict)
  exact ⟨pairs, nonempty, subset, size, fun l => degree l (mem_univ _)⟩

end Erdos64Polynomial

/-
# Parity obstruction for cubic bipartite Erdős–Gyárfás counterexamples

A nonempty set of left vertices with even incidence at each right vertex
yields a once-subdivided cubic multigraph. A parallel pair gives a square.
In the simple case the contraction is a smaller cubic counterexample.
This applies the same length doubling as Ducoffe and Dumitru, arXiv:2609.28594,
Theorem 3.8, preserving cubic regularity.
-/

namespace Erdos64Parity

open SimpleGraph Finset
open scoped Classical

universe u v

theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

/-- Four cyclically adjacent vertices with distinct opposite pairs form a square. -/
theorem square_of_four {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  have cut := cycle_of_ring G [a,b,c,d] (by simp)
    (by simp [ab.ne,ac,da.ne.symm,bc.ne,bd,cd.ne])
    (by simp [ab,bc,cd]) (by simpa using da)
  exact cut

/-- Interleave two disjoint injective cyclic vertex sequences to lift a cycle. -/
theorem interleave_cycle {V : Type*} (G : SimpleGraph V) {m : ℕ} (hm : 3 ≤ m)
    [NeZero m] (front back : Fin m → V)
    (front_inj : Function.Injective front) (back_inj : Function.Injective back)
    (apart : ∀ i j, front i ≠ back j)
    (first : ∀ i, G.Adj (front i) (back i))
    (second : ∀ i, G.Adj (back i) (front (i + 1))) : cycleGraph (2 * m) ⊑ G := by
  let seq : ℕ → V := fun j =>
    let idx : Fin m := ⟨(j / 2) % m, Nat.mod_lt _ (by omega)⟩
    if j % 2 = 0 then front idx else back idx
  let L : List V := (List.range (2 * m)).map seq
  have hL_len : L.length = 2 * m := by simp [L]
  have hL_nodup : L.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    simp only [seq] at hab
    split_ifs at hab with h1 h2
    · have hidx := front_inj hab
      have hval := congrArg Fin.val hidx
      simp only [Nat.mod_eq_of_lt (show a / 2 < m by omega),
        Nat.mod_eq_of_lt (show b / 2 < m by omega)] at hval
      omega
    · exact (apart _ _ hab).elim
    · exact (apart _ _ hab.symm).elim
    · have hidx := back_inj hab
      have hval := congrArg Fin.val hidx
      simp only [Nat.mod_eq_of_lt (show a / 2 < m by omega),
        Nat.mod_eq_of_lt (show b / 2 < m by omega)] at hval
      omega
  have hL_chain : L.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    have hj' : j + 1 < 2 * m := by simpa [L] using hj
    simp only [L, List.getElem_map, List.getElem_range]
    by_cases heven : j % 2 = 0
    · have hodd : (j + 1) % 2 ≠ 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 := by omega
      simp only [seq, heven, ↓reduceIte, hodd, hdiv]
      exact first _
    · have hnext : (j + 1) % 2 = 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
      have hlt1 : j / 2 < m := by omega
      have hlt2 : j / 2 + 1 < m := by omega
      have hidx_eq : (⟨(j / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          (⟨(j / 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) + 1 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2,
          Nat.mod_eq_of_lt (show 1 < m by omega)]
      simp only [seq, heven, ↓reduceIte, hnext, hdiv, hidx_eq]
      exact second _
  have hL_close : ∀ h : L ≠ [], G.Adj (L.getLast h) (L.head h) := by
    intro h
    have hlast : L.getLast h = seq (2 * m - 1) := by rw [List.getLast_eq_getElem]; simp [L]
    have hhead : L.head h = seq 0 := by rw [List.head_eq_getElem]; simp [L]
    rw [hlast, hhead]
    have hodd : (2 * m - 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * m - 1) / 2 = m - 1 := by omega
    have hidx0 : (⟨0, by omega⟩ : Fin m) =
        (⟨(m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) + 1 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show m - 1 < m by omega),
        Nat.mod_eq_of_lt (show 1 < m by omega), show m - 1 + 1 = m by omega, Nat.mod_self]
    simp only [seq, hodd, ↓reduceIte, hdiv, Nat.zero_div, Nat.zero_mod]
    rw [hidx0]
    exact second _
  have hcyc := cycle_of_ring G L (by omega) hL_nodup hL_chain hL_close
  exact hL_len ▸ hcyc

/-- The simple bipartite graph on the disjoint union of the incident types. -/
def incidenceGraph {L R : Type*} (rel : L → R → Prop) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl l, .inr r => rel l r
    | .inr r, .inl l => rel l r
    | _, _ => False
  symm := ⟨fun x y => by cases x <;> cases y <;> exact id⟩
  loopless := ⟨fun x => by cases x <;> exact id⟩

/-- Contract the right vertices assigned a pair of selected left neighbors.
Distinct right vertices cannot supply a parallel pair in a square-free graph. -/
theorem contract_pairs {L : Type u} {R : Type v} [Fintype L] [Fintype R] (rel : L → R → Prop)
    [DecidableRel rel] (no4 : ¬ cycleGraph 4 ⊑ incidenceGraph rel)
    (S : Finset L) (pairs : R → Finset L)
    (included : ∀ r, pairs r ⊆ S.filter (fun l => rel l r))
    (pairSize : ∀ r, (pairs r).Nonempty → (pairs r).card = 2) :
    ∃ Q : SimpleGraph S,
      (∀ a : S, Q.degree a = (univ.filter (fun r => a.val ∈ pairs r)).card) ∧
      (∀ m, 3 ≤ m → cycleGraph m ⊑ Q → cycleGraph (2 * m) ⊑ incidenceGraph rel) := by
  classical
  let G := incidenceGraph rel
  have unique_pair {a b : L} {r t : R} (hab : a ≠ b) (ar : a ∈ pairs r) (br : b ∈ pairs r)
      (at' : a ∈ pairs t) (bt : b ∈ pairs t) : r = t := by
    by_contra! ne
    exact no4 (square_of_four (G := G) (a := Sum.inl a) (b := Sum.inr r)
      (c := Sum.inl b) (d := Sum.inr t) (mem_filter.mp (included r ar)).2
      (mem_filter.mp (included r br)).2 (mem_filter.mp (included t bt)).2
      (mem_filter.mp (included t at')).2
      (fun e => hab (Sum.inl.inj e)) (fun e => ne (Sum.inr.inj e)))
  let Q : SimpleGraph S := {
    Adj := fun a b => a ≠ b ∧ ∃ r, a.val ∈ pairs r ∧ b.val ∈ pairs r
    symm := ⟨fun _ _ ⟨h, r, ha, hb⟩ => ⟨h.symm, r, hb, ha⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩
  }
  let : DecidableRel Q.Adj := fun _ _ => Classical.propDecidable _
  have other (a : S) (r : R) (ar : a.val ∈ pairs r) :
      ∃! b : S, b ≠ a ∧ b.val ∈ pairs r := by
    have cardRest : ((pairs r).erase a.val).card = 1 := by
      rw [card_erase_of_mem ar, pairSize r ⟨a.val, ar⟩]
    obtain ⟨b, hb⟩ := card_eq_one.mp cardRest
    have bmem : b ∈ (pairs r).erase a.val := by rw [hb]; simp
    obtain ⟨bne, br⟩ := mem_erase.mp bmem
    have bS := (mem_filter.mp (included r br)).1
    refine ⟨⟨b, bS⟩, ⟨fun h => bne (congrArg Subtype.val h), br⟩, ?_⟩
    intro c ⟨cne, cr⟩
    have cMem : c.val ∈ (pairs r).erase a.val :=
      mem_erase.mpr ⟨fun h => cne (Subtype.ext h), cr⟩
    exact Subtype.ext (by simpa only [hb, mem_singleton] using cMem)
  have degree (a : S) : Q.degree a = (univ.filter (fun r => a.val ∈ pairs r)).card := by
    rw [← Q.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij
      (fun r hr => (other a r (mem_filter.mp hr).2).choose) ?_ ?_ ?_
    · intro r hr
      have spec := (other a r (mem_filter.mp hr).2).choose_spec.1
      exact (Q.mem_neighborFinset ..).mpr ⟨spec.1.symm, r, (mem_filter.mp hr).2, spec.2⟩
    · intro r hr t ht same
      have h1 := (other a r (mem_filter.mp hr).2).choose_spec.1
      have h2 := (other a t (mem_filter.mp ht).2).choose_spec.1
      exact unique_pair (fun h => h1.1 (Subtype.ext h.symm))
        (mem_filter.mp hr).2 h1.2 (mem_filter.mp ht).2 (same ▸ h2.2)
    · intro b hb
      obtain ⟨ne, r, ar, br⟩ := (Q.mem_neighborFinset ..).mp hb
      let hr : r ∈ univ.filter (fun t => a.val ∈ pairs t) := mem_filter.mpr ⟨mem_univ _, ar⟩
      exact ⟨r, hr, (other a r ar).unique (other a r ar).choose_spec.1 ⟨ne.symm, br⟩⟩
  refine ⟨Q, degree, ?_⟩
  intro m hm hc
  obtain ⟨c⟩ := hc
  let : NeZero m := ⟨by omega⟩
  have step (i : Fin m) : Q.Adj (c i) (c (i + 1)) := by
    apply c.toHom.map_rel'
    apply cycleGraph_adj'.mpr
    right
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)]
  choose mid hfirst hsecond using fun i => (step i).2
  have midInj : Function.Injective mid := by
    intro i j e
    have ar : (c i).val ∈ pairs (mid j) := e ▸ hfirst i
    have br : (c (i+1)).val ∈ pairs (mid j) := e ▸ hsecond i
    have contains (x : S) (hx : x.val ∈ pairs (mid j)) :
        x = c i ∨ x = c (i+1) := by
      by_cases eq : x = c i
      · exact Or.inl eq
      · exact Or.inr ((other (c i) (mid j) ar).unique ⟨eq, hx⟩ ⟨(step i).ne.symm, br⟩)
    rcases contains (c j) (hfirst j) with e1 | e1
    · exact (c.injective e1).symm
    · have jnext : j = i + 1 := c.injective e1
      rcases contains (c (j+1)) (hsecond j) with e2 | e2
      · have e3 : j + 1 = i := c.injective e2
        have twozero : (1 : Fin m) + 1 = 0 := add_left_cancel
          (show i + (1 + 1) = i + 0 by rw [← add_assoc, ← jnext, e3, add_zero])
        have val : ((1 : Fin m) + 1).val = 0 := congrArg Fin.val twozero
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt (show 1 + 1 < m by omega)] at val
        omega
      · have e3 : j + 1 = i + 1 := c.injective e2
        exact (add_right_cancel e3).symm
  exact interleave_cycle G hm (fun i => Sum.inl (c i).val) (fun i => Sum.inr (mid i))
    (fun _ _ eq => c.injective (Subtype.ext (Sum.inl.inj eq)))
    (fun _ _ eq => midInj (Sum.inr.inj eq))
    (fun _ _ eq => by cases eq)
    (fun i => (mem_filter.mp (included (mid i) (hfirst i))).2)
    (fun i => (mem_filter.mp (included (mid i) (hsecond i))).2)


end Erdos64Parity

/-
# Projecting a bipartite graph with two marked degree defects

Two suppliers of degree two can share one artificial third neighbor. The
polynomial constraint at this neighbor rules out its selection. At most
32 suppliers suffice, so deleting a possible leaf from the contracted
graph leaves at most 21 vertices.
-/

namespace Erdos64MarkedProjection

open Finset SimpleGraph
open scoped Classical
universe u v w

/-- Select pairs from a family of neighborhoods. Two deficient suppliers
may share one artificial third neighbor when there is an extra supplier. -/
theorem select_marked_pairs {L R : Type*} [Fintype L] [Fintype R]
    (N : R → Finset L) (D : Finset R) (a : L)
    (two : ∀ r, 2 ≤ (N r).card) (ordinary : ∀ r ∉ D, 3 ≤ (N r).card)
    (count : D.card ≤ 2)
    (room : Fintype.card L < Fintype.card R ∨ (D = ∅ ∧ Fintype.card L ≤ Fintype.card R)) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ N r) ∧ (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  let : DecidableEq (Option L) := Classical.decEq _
  let padded (r : R) : Finset (Option L) :=
    if r ∈ D then insert none ((N r).map Function.Embedding.some) else (N r).map Function.Embedding.some
  have cap (r : R) : 3 ≤ (padded r).card := by
    by_cases hr : r ∈ D
    · simpa [padded, hr] using Nat.succ_le_succ (two r)
    · simpa [padded, hr] using ordinary r hr
  have choices (r : R) : ∃ e : Fin 3 ↪ Option L, ∀ i, e i ∈ padded r := by
    obtain ⟨T, sub, sz⟩ := exists_subset_card_eq (cap r)
    let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans sz)).symm
    exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun i => sub (e i).prop⟩
  choose tri allowed using choices
  let T := if D = ∅ then ((univ : Finset (Option L)).erase (some a)).erase none
    else (univ : Finset (Option L)).erase (some a)
  have enough : T.card < Fintype.card R := by
    have pos : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨a⟩
    by_cases hd : D = ∅
    · have h := room.elim Nat.le_of_lt And.right
      simp [T, hd, card_erase_of_mem, Fintype.card_option]; omega
    · have h := room.resolve_right (fun h => hd h.1)
      simpa [T, hd, card_erase_of_mem] using h
  obtain ⟨P, nonempty, within, shape, degrees⟩ := Erdos64Polynomial.exists_even_pairs_on tri T enough
  have inside {r : R} {z : Option L} (h : z ∈ P r) : z ∈ padded r := by
    obtain ⟨i, _, eq⟩ := mem_image.mp (within r h)
    exact eq ▸ allowed r i
  have none_only {r : R} (h : none ∈ P r) : r ∈ D := by
    by_contra hr
    simpa [padded, hr] using inside h
  have absent (r : R) : none ∉ P r := by
    intro h
    have hr := none_only h
    have nd : D ≠ ∅ := nonempty_iff_ne_empty.mp ⟨r, hr⟩
    have mask : none ∈ T := by simp [T, nd]
    have upper : (univ.filter (fun r => none ∈ P r)).card ≤ 2 :=
      (card_le_card (fun r h => none_only (mem_filter.mp h).2)).trans count
    have positive : 0 < (univ.filter (fun r => none ∈ P r)).card :=
      card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    have flag := degrees none mask
    dsimp only at flag
    omega
  let pairs (r : R) := (P r).eraseNone
  have sz (r : R) : (pairs r).card = (P r).card := card_eraseNone_of_not_mem (absent r)
  refine ⟨pairs, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, h⟩ := nonempty
    exact ⟨r, card_pos.mp ((sz r).symm ▸ card_pos.mpr h)⟩
  · intro r x h
    have hx := inside (mem_eraseNone.mp h)
    by_cases hr : r ∈ D <;> simpa [padded, hr] using hx
  · intro r hr
    rw [sz]
    exact shape r (card_pos.mp (sz r ▸ card_pos.mpr hr))
  · intro l diff
    have hl : some l ∈ T := by by_cases hd : D = ∅ <;> simp [T, hd, diff]
    have eq : (univ.filter (fun r => l ∈ pairs r)) = univ.filter (fun r => some l ∈ P r) := by
      ext r; simp only [pairs, mem_filter, mem_univ, mem_eraseNone, true_and]
    rw [eq]
    exact degrees (some l) hl

private theorem degree_remove_vertex {X : Type u} [Fintype X] (Q : SimpleGraph X)
    [DecidableRel Q.Adj] (a : X) (x : {y : X // y ≠ a}) :
    (Q.induce {y | y ≠ a}).degree x = if Q.Adj x.val a then Q.degree x.val - 1 else Q.degree x.val := by
  classical
  let S : Set X := {y | y ≠ a}
  have h := Q.map_neighborFinset_induce (s := S) x
  have he : Q.neighborFinset x.val ∩ S.toFinset = (Q.neighborFinset x.val).erase a := by
    ext y
    simp [S, and_comm]
  rw [he] at h
  have hc := congrArg Finset.card h
  rw [card_map, card_neighborFinset_eq_degree] at hc
  change (Q.induce S).degree x = _
  rw [hc]
  by_cases ha : Q.Adj x.val a
  · rw [if_pos ha, card_erase_of_mem ((Q.mem_neighborFinset _ _).mpr ha), card_neighborFinset_eq_degree]
  · rw [if_neg ha, erase_eq_of_notMem (by simpa using ha), card_neighborFinset_eq_degree]

/-- Contract at most 32 pairs, retaining a single mark and removing a possible leaf. -/
theorem project_to_21 {V L R : Type u} [Fintype V] [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V) (apart : ∀ l r, front l ≠ back r)
    (cap : Fintype.card R ≤ 32)
    (a : L) (pairs : R → Finset L) (somePair : ∃ r, (pairs r).Nonempty)
    (adj : ∀ r l, l ∈ pairs r → G.Adj (front l) (back r))
    (pairSize : ∀ r, (pairs r).Nonempty → (pairs r).card = 2)
    (leftDegrees : ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d)
    (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
      Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  let rel (l : L) (r : R) := G.Adj (front l) (back r)
  let d (l : L) := (univ.filter (fun r => l ∈ pairs r)).card
  let S : Finset L := univ.filter (fun l => 0 < d l)
  have memS {l : L} {r : R} (hl : l ∈ pairs r) : l ∈ S :=
    mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hl⟩⟩⟩
  have included (r : R) : pairs r ⊆ S.filter (fun l => rel l r) :=
    fun l hl => mem_filter.mpr ⟨memS hl, adj r l hl⟩
  let f : L ⊕ R → V := Sum.elim front back
  have injective : Function.Injective f := by
    rintro (l | r) (l' | r') h
    · exact congrArg Sum.inl (front.injective h)
    · exact (apart l r' h).elim
    · exact (apart l' r h.symm).elim
    · exact congrArg Sum.inr (back.injective h)
  let hom : Erdos64Parity.incidenceGraph rel →g G := ⟨f, by
    rintro (l | r) (l' | r') h
    · exact h.elim
    · exact h
    · exact (show G.Adj (front l') (back r) from h).symm
    · exact h.elim⟩
  have contained : Erdos64Parity.incidenceGraph rel ⊑ G := ⟨hom.toCopy injective⟩
  have no4' : ¬cycleGraph 4 ⊑ Erdos64Parity.incidenceGraph rel := fun h => no4 (h.trans contained)
  obtain ⟨Q, count, liftIncidence⟩ := Erdos64Parity.contract_pairs rel no4' S pairs included pairSize
  have lift (m : ℕ) (hm : 3 ≤ m) (hc : cycleGraph m ⊑ Q) : cycleGraph (2*m) ⊑ G :=
    (liftIncidence m hm hc).trans contained
  have positive (l : S) : 0 < Q.degree l := (count l).symm ▸ (mem_filter.mp l.prop).2
  have other (l : S) (h : l.val ≠ a) : 3 ≤ Q.degree l := by
    rcases leftDegrees l.val h with hz | h3
    · have hpos := positive l
      rw [count] at hpos
      omega
    · exact (count l).symm ▸ h3
  have hS : Nonempty S := by
    obtain ⟨r, l, hl⟩ := somePair
    exact ⟨⟨l, memS hl⟩⟩
  obtain ⟨z, normal⟩ : ∃ z : S, ∀ l ≠ z, 3 ≤ Q.degree l := by
    by_cases ha : a ∈ S
    · let z : S := ⟨a, ha⟩
      exact ⟨z, fun l h => other l (fun e => h (Subtype.ext e))⟩
    · exact ⟨hS.some, fun l _ => other l (fun e => ha (e ▸ l.prop))⟩
  have total : (∑ l : S, Q.degree l) ≤ 2 * Fintype.card R := by
    have hfilter (r : R) : S.filter (fun l => l ∈ pairs r) = pairs r := by
      ext l
      exact mem_filter.trans ⟨And.right, fun h => ⟨memS h, h⟩⟩
    calc
      _ = ∑ l : S, (univ.filter (fun r => l.val ∈ pairs r)).card := sum_congr rfl (fun l _ => count l)
      _ = ∑ l ∈ S, (univ.filter (fun r => l ∈ pairs r)).card := by rw [← sum_attach S]; rfl
      _ = ∑ r : R, (pairs r).card := by
        simpa only [bipartiteAbove, bipartiteBelow, hfilter] using
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun l r => l ∈ pairs r) (s := S) (t := univ)
      _ ≤ ∑ _r : R, 2 := by
        apply sum_le_sum
        intro r _
        by_cases h : (pairs r).Nonempty
        · exact (pairSize r h).le
        · simp [Finset.not_nonempty_iff_eq_empty.mp h]
      _ = _ := by simp [Nat.mul_comm]
  have lower : 3 * (Fintype.card S - 1) + Q.degree z ≤ (∑ l : S, Q.degree l) := by
    have le : (∑ _l ∈ (univ : Finset S).erase z, 3) ≤ ∑ l ∈ (univ : Finset S).erase z, Q.degree l :=
      sum_le_sum (fun l hl => normal l (mem_erase.mp hl).1)
    have hsum : (∑ l ∈ (univ : Finset S).erase z, Q.degree l) + Q.degree z = ∑ l : S, Q.degree l :=
      sum_erase_add _ _ (mem_univ z)
    have hc : (∑ _l ∈ (univ : Finset S).erase z, 3) = 3 * (Fintype.card S - 1) := by
      simp [Nat.mul_comm]
    have hz := positive z
    omega
  by_cases enough : 2 ≤ Q.degree z
  · exact ⟨S, inferInstance, Q, z, by omega, enough, normal, lift⟩
  have one : Q.degree z = 1 := by have := positive z; omega
  obtain ⟨y, adj, unique⟩ := Q.degree_eq_one_iff_existsUnique_adj.mp one
  let U : Set S := {x | x ≠ z}
  let b : U := ⟨y, adj.ne.symm⟩
  let H := Q.induce U
  have atMark : 2 ≤ H.degree b := by
    change 2 ≤ (Q.induce {x | x ≠ z}).degree b
    have eq := degree_remove_vertex Q z b
    rw [if_pos adj.symm] at eq
    have h := normal y adj.ne.symm
    have h' : 2 ≤ Q.degree b.val - 1 := by change 2 ≤ Q.degree y - 1; omega
    exact h'.trans (eq.symm.trans (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _))).le
  have away (w : U) (hw : w ≠ b) : 3 ≤ H.degree w := by
    have nd : ¬ Q.Adj w.val z := fun h => hw (Subtype.ext (unique _ h.symm))
    change 3 ≤ (Q.induce {x | x ≠ z}).degree w
    have eq := degree_remove_vertex Q z w
    rw [if_neg nd] at eq
    exact (normal w.val w.prop).trans (eq.symm.trans
      (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _))).le
  have size : Fintype.card U = Fintype.card S - 1 := by
    change Fintype.card {x : S // x ≠ z} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  exact ⟨U, inferInstance, H, b, by omega, atMark, away,
    fun m hm h => lift m hm (h.trans (SimpleGraph.Embedding.induce U).isContained)⟩

/-- Truncate the supplier class before applying pair selection. -/
private theorem choose_suppliers {V L R : Type u} [Fintype V] [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V) (apart : ∀ l r, front l ≠ back r)
    (small : Fintype.card L + Fintype.card R ≤ 64)
    (balance : Fintype.card L ≤ Fintype.card R)
    (a : L) (N : R → Finset L) (D : Finset R)
    (two : ∀ r, 2 ≤ (N r).card) (ordinary : ∀ r ∉ D, 3 ≤ (N r).card)
    (count : D.card ≤ 2) (room : Fintype.card L < Fintype.card R ∨ D = ∅)
    (adj : ∀ r l, l ∈ N r → G.Adj (front l) (back r)) (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
      Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  let k := min (Fintype.card L + 1) (Fintype.card R)
  obtain ⟨U, _, size⟩ := exists_subset_card_eq (s := (univ : Finset R)) (n := k)
    (by rw [card_univ]; exact min_le_right ..)
  have hU := (Fintype.card_coe U).trans size
  let D' : Finset U := univ.filter (fun r => r.val ∈ D)
  have hD : D'.card ≤ D.card := by
    apply card_le_card_of_injOn (fun r : U => r.val)
    · exact fun r h => (mem_filter.mp h).2
    · exact fun _ _ _ _ eq => Subtype.ext eq
  have enough : Fintype.card L < Fintype.card U ∨ (D' = ∅ ∧ Fintype.card L ≤ Fintype.card U) := by
    rcases room with h | hd
    · left; simp [hU, k, Nat.succ_le_of_lt h]
    · right
      refine ⟨by simp [D', hd], ?_⟩
      dsimp [k] at hU; omega
  obtain ⟨P, ne, sub, shape, degrees⟩ := select_marked_pairs
    (fun r : U => N r.val) D' a (fun r => two r.val)
    (fun r hr => ordinary r.val (fun h => hr (mem_filter.mpr ⟨mem_univ _, h⟩)))
    (hD.trans count) enough
  have cap : Fintype.card U ≤ 32 := by dsimp [k] at hU; omega
  exact project_to_21 G front ((Function.Embedding.subtype _).trans back)
    (fun l r => apart l r.val) cap a P ne (fun r l h => adj r.val l (sub r h)) shape degrees no4

/-- A square-free bipartite graph on at most 64 vertices, with at most two degree-two
vertices in one color, has a projection on at most 21 vertices with at most one degree-two
vertex. All cycles in the projection double in the original graph. -/
theorem marked_projection_64 {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (C : G.Coloring Bool) (small : Fintype.card V ≤ 64)
    (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v)
    (same : C s = C t) (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
      Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  let V₀ (b : Bool) := {v : V // C v ≠ b}
  let V₁ (b : Bool) := {v : V // C v = b}
  have go (b : Bool) (balance : Fintype.card (V₀ b) ≤ Fintype.card (V₁ b))
      (choice : Fintype.card (V₀ b) < Fintype.card (V₁ b) ∨ b ≠ C s) :
      ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
        Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
        ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
    let N (r : V₁ b) : Finset (V₀ b) := univ.filter (fun l => G.Adj l.val r.val)
    let D : Finset (V₁ b) := univ.filter (fun r => r.val = s ∨ r.val = t)
    have deg (r : V₁ b) : (N r).card = G.degree r.val := by
      rw [← G.card_neighborFinset_eq_degree]
      refine card_bij (fun l _ => l.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
      · exact fun l h => (G.mem_neighborFinset ..).mpr (mem_filter.mp h).2.symm
      · intro v hv
        have edge := (G.mem_neighborFinset ..).mp hv
        have other : C v ≠ b := fun e => C.valid edge (r.prop.trans e.symm)
        exact ⟨⟨v, other⟩, mem_filter.mpr ⟨mem_univ _, edge.symm⟩, rfl⟩
    have all2 (r : V₁ b) : 2 ≤ (N r).card := by
      rw [deg]
      by_cases hs : r.val = s
      · exact hs ▸ ds
      by_cases ht : r.val = t
      · exact ht ▸ dt
      exact (by decide : 2 ≤ 3).trans (ordinary _ hs ht)
    have regular (r : V₁ b) (outside : r ∉ D) : 3 ≤ (N r).card := by
      rw [deg]
      apply ordinary <;> intro e <;> exact outside (by simp [D,e])
    have count : D.card ≤ 2 := by
      apply le_trans _ (Finset.card_insert_le s {t} |>.trans (by simp))
      apply card_le_card_of_injOn (fun r : V₁ b => r.val)
      · intro r hr
        change r.val ∈ ({s, t} : Finset V)
        simpa only [mem_insert, mem_singleton] using (mem_filter.mp hr).2
      · exact fun _ _ _ _ eq => Subtype.ext eq
    have room : Fintype.card (V₀ b) < Fintype.card (V₁ b) ∨ D = ∅ := by
      rcases choice with h | h
      · exact Or.inl h
      · right
        apply eq_empty_iff_forall_notMem.mpr
        intro r hr
        rcases (mem_filter.mp hr).2 with eq | eq
        · exact h (r.prop.symm.trans (congrArg C eq))
        · exact h ((r.prop.symm.trans (congrArg C eq)).trans same.symm)
    have sides : Fintype.card (V₁ b) + Fintype.card (V₀ b) = Fintype.card V :=
      (Fintype.card_sum ..).symm.trans (Fintype.card_congr (Equiv.sumCompl (fun v => C v = b)))
    obtain ⟨a⟩ : Nonempty (V₀ b) := by
      by_cases hs : C s = b
      · obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (G.neighborFinset s).card by
          rw [card_neighborFinset_eq_degree]; omega)
        have edge := (G.mem_neighborFinset ..).mp hv
        exact ⟨⟨v, fun e => C.valid edge (hs.trans e.symm)⟩⟩
      · exact ⟨⟨s, hs⟩⟩
    exact choose_suppliers (L := V₀ b) (R := V₁ b) G (Function.Embedding.subtype _) (Function.Embedding.subtype _)
      (fun l r h => l.prop ((congrArg C h).trans r.prop)) (by omega) balance a N D
      all2 regular count room (fun _ _ h => (mem_filter.mp h).2) no4
  let b := C s
  by_cases lt : Fintype.card (V₀ b) < Fintype.card (V₁ b)
  · exact go b lt.le (Or.inl lt)
  · have h0 : Fintype.card (V₀ (!b)) = Fintype.card (V₁ b) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun v => by cases hv : C v <;> cases b <;> decide)
    have h1 : Fintype.card (V₁ (!b)) = Fintype.card (V₀ b) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun v => by cases hv : C v <;> cases b <;> decide)
    apply go (!b) (by omega) (Or.inr ?_)
    change (!b) ≠ b
    cases b <;> decide

/-- The order-21 finite assertion yields a 32-cycle in the marked bipartite graph. -/
theorem cycle32_of_near21 {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (C : G.Coloring Bool) (small : Fintype.card V ≤ 64)
    (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v)
    (same : C s = C t) (no4 : ¬cycleGraph 4 ⊑ G)
    (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (near21 : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
      Fintype.card W ≤ 21 → 2 ≤ H.degree z → (∀ w ≠ z, 3 ≤ H.degree w) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) : cycleGraph 32 ⊑ G := by
  classical
  obtain ⟨W, fin, H, z, size, lower, away, lift⟩ :=
    marked_projection_64 G s t C small ds dt ordinary same no4
  obtain ⟨k, hk, hc⟩ := near21 W H z size lower away
  have bound : 2^k ≤ 21 := by
    obtain ⟨f⟩ := hc
    have h := Fintype.card_le_of_injective f f.injective
    simpa only [Fintype.card_fin] using h.trans size
  have up : k ≤ 4 := by
    by_contra! more
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) more
    change 32 ≤ 2^k at h
    omega
  interval_cases k
  · exact (no8 (lift _ (by decide) hc)).elim
  · exact (no16 (lift _ (by decide) hc)).elim
  · exact lift _ (by decide) hc

end Erdos64MarkedProjection

/-
# Pair selection with arbitrary marked suppliers

Use two copies of the incidence relation. Each deficient supplier has one
shared artificial neighbor across its two copies. That neighbor is subject
to the polynomial constraint, so its selected degree, at most two, vanishes.
-/

namespace Erdos64MixedMarks
open Finset SimpleGraph
open scoped Classical
universe u

/-- A supplier with two neighbors costs one binary variable; an ordinary supplier costs zero
from the full variable budget of twice the number of suppliers. -/
theorem select_weighted_pairs {L R : Type u} [Fintype L] [Fintype R]
    (N : R → Finset L) (D : Finset R) (a : L)
    (two : ∀ r, 2 ≤ (N r).card) (ordinary : ∀ r ∉ D, 3 ≤ (N r).card)
    (budget : 2 * Fintype.card L + D.card < 2 * Fintype.card R + 2) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ N r) ∧ (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  let A := (Bool × L) ⊕ ↥D
  let : DecidableEq A := Classical.decEq _
  let tag (b : Bool) : L ↪ A := ⟨fun l => Sum.inl (b,l), fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2⟩
  let pad (q : Bool × R) : Finset A := if h : q.2 ∈ D then insert (Sum.inr ⟨q.2,h⟩) ((N q.2).map (tag q.1))
    else (N q.2).map (tag q.1)
  have disjoint (d : D) (q : Bool × R) : Sum.inr d ∉ (N q.2).map (tag q.1) := by simp [tag]
  have cap (q : Bool × R) : 3 ≤ (pad q).card := by
    by_cases h : q.2 ∈ D
    · simp only [pad, dif_pos h, card_insert_of_notMem (disjoint _ _), card_map]
      exact Nat.succ_le_succ (two _)
    · simpa [pad,h] using ordinary _ h
  have choices (q : Bool × R) : ∃ e : Fin 3 ↪ A, ∀ i, e i ∈ pad q := by
    obtain ⟨U, inU, size⟩ := exists_subset_card_eq (cap q)
    let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe U).trans size)).symm
    exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun i => inU (e i).prop⟩
  choose triple allowed using choices
  let T := ((univ : Finset A).erase (tag false a)).erase (tag true a)
  have diff : tag true a ≠ tag false a := fun h => Bool.noConfusion (Prod.mk.inj (Sum.inl.inj h)).1
  have enough : T.card < Fintype.card (Bool × R) := by
    have h := Fintype.card_pos_iff.mpr (show Nonempty L from ⟨a⟩)
    change (((univ : Finset A).erase (tag false a)).erase (tag true a)).card < _
    rw [card_erase_of_mem (mem_erase.mpr ⟨diff,mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ]
    change Fintype.card ((Bool × L) ⊕ ↥D) - 1 - 1 < _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
    omega
  obtain ⟨P, used, sub, shape, degrees⟩ := Erdos64Polynomial.exists_even_pairs_on triple T enough
  have inside {q : Bool × R} {y : A} (h : y ∈ P q) : y ∈ pad q := by
    obtain ⟨i, _, e⟩ := mem_image.mp (sub q h)
    exact e ▸ allowed q i
  have only {q : Bool × R} (d : D) (h : Sum.inr d ∈ P q) : q.2 = d.val := by
    have hx := inside h
    by_cases hd : q.2 ∈ D
    · rw [show pad q = insert (Sum.inr ⟨q.2,hd⟩) ((N _).map (tag _)) from dif_pos hd] at hx
      exact (congrArg Subtype.val (Sum.inr.inj ((mem_insert.mp hx).resolve_right (disjoint _ _)))).symm
    · rw [show pad q = (N _).map (tag _) from dif_neg hd] at hx
      exact (disjoint _ _ hx).elim
  have noDummy (q : Bool × R) (d : D) : Sum.inr d ∉ P q := by
    intro h
    have hz : Sum.inr d ∈ T := by simp [T,tag]
    have flag := degrees (Sum.inr d) hz
    dsimp only at flag
    have upper : (univ.filter (fun q => Sum.inr d ∈ P q)).card ≤ (univ : Finset Bool).card := by
      apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
      intro p hp q hq eq
      exact Prod.ext eq ((only _ (mem_filter.mp hp).2).trans (only _ (mem_filter.mp hq).2).symm)
    have positive := card_pos.mpr (show (univ.filter (fun q => Sum.inr d ∈ P q)).Nonempty from
      ⟨q, mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    simp only [card_univ, Fintype.card_bool] at upper
    omega
  have real {q : Bool × R} {y : A} (h : y ∈ P q) : y ∈ (N q.2).map (tag q.1) := by
    have hx := inside h
    by_cases hd : q.2 ∈ D
    · rw [show pad q = insert (Sum.inr ⟨q.2,hd⟩) ((N _).map (tag _)) from dif_pos hd] at hx
      exact (mem_insert.mp hx).resolve_left (fun e => noDummy q _ (e ▸ h))
    · simpa [pad,hd] using hx
  obtain ⟨⟨b, r₀⟩, used₀⟩ := used
  let pairs (r : R) := (N r).filter (fun l => tag b l ∈ P (b,r))
  have sz (r : R) : (pairs r).card = (P (b,r)).card := by
    apply Finset.card_bij (fun l _ => tag b l)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ e => (tag b).injective e
    · intro y hy
      obtain ⟨l, hl, e⟩ := mem_map.mp (real hy)
      exact ⟨l, mem_filter.mpr ⟨hl,e ▸ hy⟩,e⟩
  refine ⟨pairs, ⟨r₀,card_pos.mp ((sz r₀).symm ▸ card_pos.mpr used₀)⟩,
    (fun r => filter_subset _ _), ?_, ?_⟩
  · intro r hr
    rw [sz]
    exact shape _ (card_pos.mp (sz r ▸ card_pos.mpr hr))
  · intro l ne
    have keep : tag b l ∈ T := mem_erase.mpr
      ⟨fun h => ne (Prod.mk.inj (Sum.inl.inj h)).2,
       mem_erase.mpr ⟨fun h => ne (Prod.mk.inj (Sum.inl.inj h)).2, mem_univ _⟩⟩
    have count : (univ.filter (fun r => l ∈ pairs r)).card = (univ.filter (fun q => tag b l ∈ P q)).card := by
      refine Finset.card_bij (fun r _ => (b,r)) ?_ (fun _ _ _ _ e => (Prod.mk.inj e).2) ?_
      · exact fun r hr => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hr).2).2⟩
      · rintro ⟨b',r⟩ h
        have hp := (mem_filter.mp h).2
        obtain ⟨l',hl',eq⟩ := mem_map.mp (real hp)
        have e' : (b',l') = (b,l) := Sum.inl.inj eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e'
        exact ⟨r,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨hl',hp⟩⟩,rfl⟩
    rw [count]
    exact degrees _ keep

/-- Two degree-two vertices in opposite color classes also admit the order-21 projection. -/
theorem opposite_marks_projection_64 {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (C : G.Coloring Bool) (small : Fintype.card V ≤ 64)
    (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v)
    (different : C s ≠ C t) (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
      Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  let V₀ (b : Bool) := {v : V // C v ≠ b}
  let V₁ (b : Bool) := {v : V // C v = b}
  have go (b : Bool) (balance : Fintype.card (V₀ b) ≤ Fintype.card (V₁ b))
      :
      ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
        Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
        ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
    let N (r : V₁ b) : Finset (V₀ b) := univ.filter (fun l => G.Adj l.val r.val)
    let D : Finset (V₁ b) := univ.filter (fun r => r.val = s ∨ r.val = t)
    have deg (r : V₁ b) : (N r).card = G.degree r.val := by
      rw [← G.card_neighborFinset_eq_degree]
      refine card_bij (fun l _ => l.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
      · exact fun l h => (G.mem_neighborFinset ..).mpr (mem_filter.mp h).2.symm
      · intro v hv
        have edge := (G.mem_neighborFinset ..).mp hv
        have other : C v ≠ b := fun e => C.valid edge (r.prop.trans e.symm)
        exact ⟨⟨v, other⟩, mem_filter.mpr ⟨mem_univ _, edge.symm⟩, rfl⟩
    have all2 (r : V₁ b) : 2 ≤ (N r).card := by
      rw [deg]
      by_cases hs : r.val = s
      · exact hs ▸ ds
      by_cases ht : r.val = t
      · exact ht ▸ dt
      exact (by decide : 2 ≤ 3).trans (ordinary _ hs ht)
    have regular (r : V₁ b) (outside : r ∉ D) : 3 ≤ (N r).card := by
      rw [deg]
      apply ordinary <;> intro e <;> exact outside (by simp [D,e])
    have one : D.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro r hr q hq
      rcases (mem_filter.mp hr).2 with hs | ht <;> rcases (mem_filter.mp hq).2 with hs' | ht'
      · exact Subtype.ext (hs.trans hs'.symm)
      · exact (different ((congrArg C hs).symm.trans (r.prop.trans (q.prop.symm.trans (congrArg C ht'))))).elim
      · exact (different ((congrArg C hs').symm.trans (q.prop.trans (r.prop.symm.trans (congrArg C ht))))).elim
      · exact Subtype.ext (ht.trans ht'.symm)
    have sides : Fintype.card (V₁ b) + Fintype.card (V₀ b) = Fintype.card V :=
      (Fintype.card_sum ..).symm.trans (Fintype.card_congr (Equiv.sumCompl (fun v => C v = b)))
    obtain ⟨a⟩ : Nonempty (V₀ b) := by
      by_cases hs : C s = b
      · obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (G.neighborFinset s).card by
          rw [card_neighborFinset_eq_degree]; omega)
        have edge := (G.mem_neighborFinset ..).mp hv
        exact ⟨⟨v, fun e => C.valid edge (hs.trans e.symm)⟩⟩
      · exact ⟨⟨s, hs⟩⟩
    obtain ⟨U, _, amount⟩ := exists_subset_card_eq (s := (univ : Finset (V₁ b)))
      (n := Fintype.card (V₀ b)) (by simpa using balance)
    have hU := (Fintype.card_coe U).trans amount
    let D' : Finset U := univ.filter (fun r => r.val ∈ D)
    have count : D'.card ≤ D.card := by
      apply card_le_card_of_injOn (fun r : U => r.val)
      · exact fun r h => (mem_filter.mp h).2
      · exact fun _ _ _ _ eq => Subtype.ext eq
    obtain ⟨P, ne, sub, shape, degrees⟩ := select_weighted_pairs (fun r : U => N r.val) D' a
      (fun r => all2 r.val) (fun r h => regular r.val (fun hd => h (mem_filter.mpr ⟨mem_univ _,hd⟩)))
      (by omega)
    let front : V₀ b ↪ V := Function.Embedding.subtype _
    let back : U ↪ V := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
    have apart (l : V₀ b) (r : U) : front l ≠ back r :=
      fun h => l.prop ((congrArg C h).trans r.val.prop)
    exact Erdos64MarkedProjection.project_to_21 G front back apart (by omega) a P ne
      (fun r l h => (mem_filter.mp (sub r h)).2) shape degrees no4
  let b := C s
  by_cases lt : Fintype.card (V₀ b) < Fintype.card (V₁ b)
  · exact go b lt.le
  · have h0 : Fintype.card (V₀ (!b)) = Fintype.card (V₁ b) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun v => by cases hv : C v <;> cases b <;> decide)
    have h1 : Fintype.card (V₁ (!b)) = Fintype.card (V₀ b) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun v => by cases hv : C v <;> cases b <;> decide)
    exact go (!b) (by omega)

/-- The locations of the two marked vertices may be arbitrary. -/
theorem marked_projection_64_any_colors {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (C : G.Coloring Bool) (small : Fintype.card V ≤ 64)
    (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v)
    (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
      Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  by_cases same : C s = C t
  · exact Erdos64MarkedProjection.marked_projection_64 G s t C small ds dt ordinary same no4
  · exact opposite_marks_projection_64 G s t C small ds dt ordinary same no4

/-- The finite order-21 assertion yields a 32-cycle for either placement of the marks. -/
theorem cycle32_of_near21_any_colors {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (C : G.Coloring Bool) (small : Fintype.card V ≤ 64)
    (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v)
    (no4 : ¬cycleGraph 4 ⊑ G)
    (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (near21 : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
      Fintype.card W ≤ 21 → 2 ≤ H.degree z → (∀ w ≠ z, 3 ≤ H.degree w) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) : cycleGraph 32 ⊑ G := by
  classical
  obtain ⟨W, fin, H, z, size, lower, away, lift⟩ :=
    marked_projection_64_any_colors G s t C small ds dt ordinary no4
  obtain ⟨k, hk, hc⟩ := near21 W H z size lower away
  have bound : 2^k ≤ 21 := by
    obtain ⟨f⟩ := hc
    have h := Fintype.card_le_of_injective f f.injective
    simpa only [Fintype.card_fin] using h.trans size
  have up : k ≤ 4 := by
    by_contra! more
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) more
    change 32 ≤ 2^k at h
    omega
  interval_cases k
  · exact (no8 (lift _ (by decide) hc)).elim
  · exact (no16 (lift _ (by decide) hc)).elim
  · exact lift _ (by decide) hc

end Erdos64MixedMarks

/-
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
    exact no4 (Erdos64Parity.square_of_four (inc r u ur) (inc r v vr).symm (inc q v vq)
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

/- Pruning leaves while keeping at most two degree defects. -/

namespace Erdos64TwoCore
open Finset SimpleGraph
open scoped Classical
universe u

private theorem remove_non_neighbor {X : Type u} [Fintype X] (G : SimpleGraph X)
    [DecidableRel G.Adj] (a : X) (x : {v : X // v ≠ a}) (na : ¬G.Adj x.val a) :
    (G.induce {v | v ≠ a}).degree x = G.degree x.val := by
  classical
  let S : Set X := {v | v ≠ a}
  have h := G.map_neighborFinset_induce (s := S) x
  have eq : G.neighborFinset x.val ∩ S.toFinset = G.neighborFinset x.val := by
    apply inter_eq_left.mpr
    intro y hy
    apply Set.mem_toFinset.mpr
    change y ≠ a
    exact fun e => na (Eq.mp (congrArg (G.Adj x.val) e) ((G.mem_neighborFinset ..).mp hy))
  rw [eq] at h
  exact (by simpa only [card_map, card_neighborFinset_eq_degree] using congrArg Finset.card h)

private theorem prune (n : ℕ) : ∀ {X : Type u} [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (D : Finset X), Fintype.card X = n → 3 ≤ n → D.card ≤ 2 →
    (∀ x ∉ D, 3 ≤ G.degree x) →
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (M : Finset W),
      3 ≤ Fintype.card W ∧ M.card ≤ 2 ∧ (∀ w, 2 ≤ H.degree w) ∧
      (∀ w ∉ M, 3 ≤ H.degree w) ∧ H ⊑ G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X fx G dg D hn large cap normal
    classical
    by_cases done : ∀ x, 2 ≤ G.degree x
    · exact ⟨X, fx, G, dg, D, hn ▸ large, cap, done, normal, .refl G⟩
    push Not at done
    obtain ⟨v, dv⟩ := done
    have marked : v ∈ D := by by_contra h; have := normal v h; omega
    obtain ⟨old, -, outside⟩ := exists_mem_notMem_of_card_lt_card
      (show D.card < (univ : Finset X).card by rw [card_univ]; omega)
    have degree := normal old outside
    have order := G.degree_lt_card_verts old
    let Y := {y : X // y ≠ v}
    let H := G.induce {y | y ≠ v}
    let E := (D.erase v) ∪ G.neighborFinset v
    let M : Finset Y := univ.filter (fun y => y.val ∈ E)
    have bound : M.card ≤ 2 := by
      have le : M.card ≤ E.card := by
        apply card_le_card_of_injOn Subtype.val (fun y h => (mem_filter.mp h).2)
        exact fun _ _ _ _ eq => Subtype.ext eq
      have ue := card_union_le (D.erase v) (G.neighborFinset v)
      rw [card_erase_of_mem marked, card_neighborFinset_eq_degree] at ue
      change M.card ≤ (D.erase v ∪ G.neighborFinset v).card at le
      omega
    have reg (y : Y) (hy : y ∉ M) : 3 ≤ H.degree y := by
      have no : y.val ∉ E := fun h => hy (mem_filter.mpr ⟨mem_univ _, h⟩)
      have old : y.val ∉ D := fun h => no (mem_union_left _ (mem_erase.mpr ⟨y.prop,h⟩))
      have na : ¬G.Adj y.val v := fun h => no (mem_union_right _ ((G.mem_neighborFinset ..).mpr h.symm))
      have same := remove_non_neighbor G v y na
      exact (normal _ old).trans (same.symm.trans
        (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _))).le
    have cardY : Fintype.card Y = n - 1 := by
      change Fintype.card {y : X // ¬y = v} = _
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn]
    obtain ⟨W, fw, Q, dq, T, sz, tc, lo, away, sub⟩ :=
      ih (n-1) (by omega) H M cardY (by omega) bound reg
    exact ⟨W, fw, Q, dq, T, sz, tc, lo, away, sub.trans (SimpleGraph.Embedding.induce _).isContained⟩

/-- A finite simple graph with at most two marked vertices, at least three vertices
and at most 31 edges contains a nonempty order-21 subgraph of minimum degree two
with at most two degree-two vertices. Every unmarked input vertex must have degree three or more. -/
theorem two_core_21 {X : Type u} [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (D : Finset X) (large : 3 ≤ Fintype.card X) (cap : D.card ≤ 2)
    (normal : ∀ x ∉ D, 3 ≤ G.degree x) (edges : G.edgeFinset.card ≤ 31) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (M : Finset W),
      3 ≤ Fintype.card W ∧ Fintype.card W ≤ 21 ∧ M.card ≤ 2 ∧
      (∀ w, 2 ≤ H.degree w) ∧ (∀ w ∉ M, 3 ≤ H.degree w) ∧ H ⊑ G := by
  classical
  obtain ⟨W, fw, H, dh, M, sz, mc, lo, away, sub⟩ := prune _ G D rfl large cap normal
  obtain ⟨f⟩ := sub
  have hedge := Fintype.card_le_of_embedding f.mapEdgeSet
  rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeSet] at hedge
  have lower : ∑ w : W, (if w ∈ M then 2 else 3) ≤ ∑ w, H.degree w := by
    apply sum_le_sum
    intro w _
    by_cases h : w ∈ M <;> simp [h,lo,away]
  have total : ∑ w : W, (if w ∈ M then 2 else 3) = 2*M.card + 3*(Fintype.card W - M.card) := by
    have yes : univ.filter (fun w : W => w ∈ M) = M := by ext; simp
    have no : univ.filter (fun w : W => w ∉ M) = Mᶜ := by ext; simp
    simp only [sum_ite, sum_const, nsmul_eq_mul, yes, no, card_compl]
    simp [Nat.mul_comm]
  rw [total, H.sum_degrees_eq_twice_card_edges] at lower
  exact ⟨W, fw, H, dh, M, sz, by omega, mc, lo, away, ⟨f⟩⟩

end Erdos64TwoCore

/- Project a graph whose deletion of one vertex admits a proper two-coloring. -/

namespace Erdos64ApexProjection
open Finset SimpleGraph
open scoped Classical
universe u

/-- Project the selected pairs with two exempt receivers. Shielding their mutual edge
guarantees an ordinary vertex in the graph before pruning. -/
theorem project_two_exempt {V L R : Type u} [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V) (apart : ∀ l r, front l ≠ back r)
    (N : R → Finset L) (adjacent : ∀ r l, l ∈ N r → G.Adj (front l) (back r))
    (minimum : ∀ r, 3 ≤ (N r).card) (balance : Fintype.card L ≤ Fintype.card R + 1)
    (u v : L) (different : u ≠ v) (cap : Fintype.card R ≤ 31) (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (M : Finset W),
      3 ≤ Fintype.card W ∧ Fintype.card W ≤ 21 ∧ M.card ≤ 2 ∧
      (∀ w, 2 ≤ H.degree w) ∧ (∀ w ∉ M, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  obtain ⟨pairs, somePair, sub, pairSize, shield, leftDegrees⟩ :=
    Erdos64ApexPairs.shielded_pairs G front back N adjacent minimum balance u v different no4
  have adj (r : R) (l : L) (h : l ∈ pairs r) := adjacent r l (sub r h)
  let rel (l : L) (r : R) := G.Adj (front l) (back r)
  let d (l : L) := (univ.filter (fun r => l ∈ pairs r)).card
  let S : Finset L := univ.filter (fun l => 0 < d l)
  have memS {l : L} {r : R} (hl : l ∈ pairs r) : l ∈ S :=
    mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hl⟩⟩⟩
  have included (r : R) : pairs r ⊆ S.filter (fun l => rel l r) :=
    fun l hl => mem_filter.mpr ⟨memS hl, adj r l hl⟩
  let f : L ⊕ R → V := Sum.elim front back
  have injective : Function.Injective f := by
    rintro (l | r) (l' | r') h
    · exact congrArg Sum.inl (front.injective h)
    · exact (apart l r' h).elim
    · exact (apart l' r h.symm).elim
    · exact congrArg Sum.inr (back.injective h)
  let hom : Erdos64Parity.incidenceGraph rel →g G := ⟨f, by
    rintro (l | r) (l' | r') h
    · exact h.elim
    · exact h
    · exact (show G.Adj (front l') (back r) from h).symm
    · exact h.elim⟩
  have contained : Erdos64Parity.incidenceGraph rel ⊑ G := ⟨hom.toCopy injective⟩
  have no4' : ¬cycleGraph 4 ⊑ Erdos64Parity.incidenceGraph rel := fun h => no4 (h.trans contained)
  obtain ⟨Q, count, liftIncidence⟩ := Erdos64Parity.contract_pairs rel no4' S pairs included pairSize
  have lift (m : ℕ) (hm : 3 ≤ m) (hc : cycleGraph m ⊑ Q) : cycleGraph (2*m) ⊑ G :=
    (liftIncidence m hm hc).trans contained
  have positive (l : S) : 0 < Q.degree l := (count l).symm ▸ (mem_filter.mp l.prop).2
  let M : Finset S := univ.filter (fun x => x.val = u ∨ x.val = v)
  have normal (l : S) (h : l ∉ M) : 3 ≤ Q.degree l := by
    have hu : l.val ≠ u := fun e => h (by simp [M,e])
    have hv : l.val ≠ v := fun e => h (by simp [M,e])
    rcases leftDegrees l.val hu hv with empty | many
    · have pos := positive l
      rw [count] at pos
      omega
    · exact (count l).symm ▸ many
  have low : M.card ≤ 2 := by
    apply le_trans _ (Finset.card_insert_le u {v} |>.trans (by simp))
    apply card_le_card_of_injOn (fun l : S => l.val)
    · intro l hl
      change l.val ∈ ({u,v} : Finset L)
      simpa only [mem_insert, mem_singleton] using (mem_filter.mp hl).2
    · exact fun _ _ _ _ eq => Subtype.ext eq
  have large : 3 ≤ Fintype.card S := by
    obtain ⟨r, hr⟩ := somePair
    have existsOrdinary : ∃ x ∈ pairs r, x ≠ u ∧ x ≠ v := by
      by_contra! fails
      have cover : pairs r ⊆ {u,v} := by
        intro x hx
        by_cases eq : x = u
        · simp [eq]
        · simp [fails x hx eq]
      have eq : pairs r = {u,v} := Finset.eq_of_subset_of_card_le cover
        (by rw [pairSize r hr, Finset.card_pair different])
      exact shield r (by simp [eq]) (by simp [eq])
    obtain ⟨x,hx,hu,hv⟩ := existsOrdinary
    let w : S := ⟨x,memS hx⟩
    have deg := normal w (by simp [M,w,hu,hv])
    exact deg.trans (Q.degree_lt_card_verts w).le
  have total : (∑ l : S, Q.degree l) ≤ 2 * Fintype.card R := by
    have hfilter (r : R) : S.filter (fun l => l ∈ pairs r) = pairs r := by
      ext l
      exact mem_filter.trans ⟨And.right, fun h => ⟨memS h, h⟩⟩
    calc
      _ = ∑ l : S, (univ.filter (fun r => l.val ∈ pairs r)).card := sum_congr rfl (fun l _ => count l)
      _ = ∑ l ∈ S, (univ.filter (fun r => l ∈ pairs r)).card := by rw [← sum_attach S]; rfl
      _ = ∑ r : R, (pairs r).card := by
        simpa only [bipartiteAbove, bipartiteBelow, hfilter] using
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun l r => l ∈ pairs r) (s := S) (t := univ)
      _ ≤ ∑ _r : R, 2 := by
        apply sum_le_sum
        intro r _
        by_cases h : (pairs r).Nonempty
        · exact (pairSize r h).le
        · simp [Finset.not_nonempty_iff_eq_empty.mp h]
      _ = _ := by simp [Nat.mul_comm]
  have edges : Q.edgeFinset.card ≤ 31 := by
    rw [Q.sum_degrees_eq_twice_card_edges] at total
    omega
  obtain ⟨W,fw,H,dh,Z,large',size,marks,two,reg,contained⟩ :=
    Erdos64TwoCore.two_core_21 Q M large low normal edges
  exact ⟨W,fw,H,dh,Z,large',size,marks,two,reg,
    fun m hm hc => lift m hm (hc.trans contained)⟩

/-- Every square-free graph of minimum degree three on at most 64 vertices whose
deletion of one vertex is bipartite projects to an order-21 graph with two marked
degree defects. -/
theorem apex_projection_64 {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (minimum : ∀ v, 3 ≤ G.degree v) (size : Fintype.card V ≤ 64)
    (bip : (G.induce {x | x ≠ z}).IsBipartite) (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (M : Finset W),
      3 ≤ Fintype.card W ∧ Fintype.card W ≤ 21 ∧ M.card ≤ 2 ∧
      (∀ w, 2 ≤ H.degree w) ∧ (∀ w ∉ M, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  let Y := {x : V // x ≠ z}
  let C : (G.induce {x | x ≠ z}).Coloring Bool := bip.toColoring (by simp)
  let B (b : Bool) := {y : Y // C y ≠ b}
  let R (b : Bool) := {y : Y // C y = b}
  have cardY : Fintype.card Y = Fintype.card V - 1 := by
    change Fintype.card {x : V // ¬x = z} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  obtain ⟨b, balance⟩ : ∃ b : Bool, Fintype.card (B b) ≤ Fintype.card (R b) := by
    by_cases h : Fintype.card (B false) ≤ Fintype.card (R false)
    · exact ⟨false,h⟩
    · refine ⟨true,?_⟩
      change Fintype.card {y : Y // C y ≠ true} ≤ Fintype.card {y : Y // C y = true}
      change ¬Fintype.card {y : Y // C y ≠ false} ≤ Fintype.card {y : Y // C y = false} at h
      simpa only [Bool.not_eq_true, Bool.not_eq_false] using (Nat.le_of_not_ge h)
  have counts : Fintype.card (R b) + Fintype.card (B b) = Fintype.card Y :=
    (Fintype.card_sum ..).symm.trans (Fintype.card_congr (Equiv.sumCompl (fun x : Y => C x = b)))
  let L := B b ⊕ Unit
  let front : L ↪ V := {
    toFun := Sum.elim (fun x : B b => x.val.val) (fun _ => z)
    inj' := by
      rintro (x | x) (y | y) h
      · exact congrArg Sum.inl (Subtype.ext (Subtype.ext h))
      · exact (x.val.prop h).elim
      · exact (y.val.prop h.symm).elim
      · exact congrArg Sum.inr (Subsingleton.elim _ _) }
  let back : R b ↪ V := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
  have apart (l : L) (r : R b) : front l ≠ back r := by
    cases l with
    | inl x => exact fun e => x.prop ((congrArg C (Subtype.ext e)).trans r.prop)
    | inr x => exact fun e => r.val.prop e.symm
  let N (r : R b) := (univ : Finset L).filter (fun l => G.Adj (front l) (back r))
  have enough (r : R b) : 3 ≤ (N r).card := by
    have eq : (N r).card = (G.neighborFinset (back r)).card := by
      apply Finset.card_bij (fun l _ => front l)
      · exact fun l hl => (G.mem_neighborFinset ..).mpr (mem_filter.mp hl).2.symm
      · exact fun _ _ _ _ h => front.injective h
      · intro v hv
        have e := (G.mem_neighborFinset ..).mp hv
        by_cases vz : v = z
        · subst v
          exact ⟨Sum.inr (),mem_filter.mpr ⟨mem_univ _,e.symm⟩,rfl⟩
        · let y : Y := ⟨v,vz⟩
          have ed : (G.induce {x | x ≠ z}).Adj r.val y := e
          have py : C y ≠ b := fun h => C.valid ed (r.prop.trans h.symm)
          exact ⟨Sum.inl ⟨y,py⟩,mem_filter.mpr ⟨mem_univ _,e.symm⟩,rfl⟩
    rw [eq, card_neighborFinset_eq_degree]
    exact minimum _
  have rne : Nonempty (R b) := by
    have h0 := G.degree_lt_card_verts z
    have h1 := minimum z
    exact Fintype.card_pos_iff.mp (by omega)
  have cardL : Fintype.card L = Fintype.card (B b) + 1 := by simp [L]
  have hasB : Nonempty (B b) := by
    have le := card_le_univ (N rne.some)
    have h := enough rne.some
    exact Fintype.card_pos_iff.mp (by omega)
  obtain ⟨U, _, nU⟩ := exists_subset_card_eq (s := (univ : Finset (R b)))
    (n := Fintype.card (B b)) (by simpa using balance)
  have rows := (Fintype.card_coe U).trans nU
  exact project_two_exempt G front ((Function.Embedding.subtype _).trans back)
    (fun l r => apart l r.val) (fun r : U => N r.val)
    (fun _ _ h => (mem_filter.mp h).2) (fun r => enough r.val) (by omega)
    (Sum.inr ()) (Sum.inl hasB.some) (by simp) (by omega) no4


end Erdos64ApexProjection

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro V _ G _ z
  exact Erdos64ApexProjection.apex_projection_64 G z
