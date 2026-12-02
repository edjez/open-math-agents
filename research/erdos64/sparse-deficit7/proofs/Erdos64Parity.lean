import Mathlib

/-!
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

/-- A nonempty set of at most three elements and even cardinality has cardinality two. -/
theorem card_two_of_even {L : Type*} (S : Finset L) (ne : S.Nonempty) (le : S.card ≤ 3)
    (even : Even S.card) : S.card = 2 := by
  have pos := card_pos.mpr ne
  obtain ⟨d, hd⟩ := even
  omega

/-- A minimum-order cubic counterexample cannot contain a nonempty even
incidence set on one side of a cubic bipartite representation. -/
theorem even_incidence_eq_empty {L : Type u} {R : Type v} [Fintype L] [Fintype R] (rel : L → R → Prop)
    [DecidableRel rel]
    (left : ∀ l, (univ.filter (rel l)).card = 3)
    (right : ∀ r, (univ.filter (fun l => rel l r)).card = 3)
    (bad : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ incidenceGraph rel)
    (smaller : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card (L ⊕ R) → Nonempty W → (∀ v, Q.degree v = 3) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q)
    (S : Finset L) (even : ∀ r, Even ((S.filter (fun l => rel l r)).card)) : S = ∅ := by
  classical
  by_contra! nonemptyS
  let hits (r : R) := S.filter (fun l => rel l r)
  have two (r : R) (h : (hits r).Nonempty) : (hits r).card = 2 := by
    have bound : (hits r).card ≤ 3 := (card_le_card (filter_subset_filter _ (subset_univ S))).trans
      (right r).le
    exact card_two_of_even _ h bound (even r)
  obtain ⟨Q, count, lift⟩ := contract_pairs rel (bad 2 (by decide)) S hits (fun _ => Subset.rfl) two
  have degree (a : S) : Q.degree a = 3 := by
    rw [count, ← left a.val]
    congr 1
    ext r
    simp [hits, a.property]
  have size : Fintype.card S < Fintype.card (L ⊕ R) := by
    obtain ⟨u, hu⟩ := nonemptyS
    have oneR : Nonempty R := by
      obtain ⟨r, _⟩ := card_pos.mp (show 0 < (univ.filter (rel u)).card by rw [left]; decide)
      exact ⟨r⟩
    have bound := Fintype.card_le_of_injective (fun x : S => x.val) Subtype.val_injective
    rw [Fintype.card_sum]
    have pos := Fintype.card_pos_iff.mpr oneR
    omega
  obtain ⟨k, hk, c⟩ := smaller S Q size ⟨⟨nonemptyS.choose, nonemptyS.choose_spec⟩⟩ degree
  have hm : 3 ≤ 2 ^ k := (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
  apply bad (k + 1) (by omega)
  rw [pow_succ, Nat.mul_comm]
  exact lift _ hm c

/-- A singleton odd syndrome contracts to a graph with exactly one degree-two
vertex. The exceptional right vertex loses one incident edge before contraction. -/
theorem contract_singleton_syndrome {L : Type u} {R : Type v} [Fintype L] [Fintype R] (rel : L → R → Prop)
    [DecidableRel rel]
    (left : ∀ l, (univ.filter (rel l)).card = 3)
    (right : ∀ r, (univ.filter (fun l => rel l r)).card = 3)
    (no4 : ¬ cycleGraph 4 ⊑ incidenceGraph rel)
    (S : Finset L) (r₀ : R) (odd : Odd ((S.filter (fun l => rel l r₀)).card))
    (even : ∀ r ≠ r₀, Even ((S.filter (fun l => rel l r)).card)) :
    ∃ (z : S) (Q : SimpleGraph S),
      Q.degree z = 2 ∧ (∀ x, x ≠ z → Q.degree x = 3) ∧
      (∀ m, 3 ≤ m → cycleGraph m ⊑ Q → cycleGraph (2 * m) ⊑ incidenceGraph rel) := by
  classical
  let hits (r : R) := S.filter (fun l => rel l r)
  have bound (r : R) : (hits r).card ≤ 3 :=
    (card_le_card (filter_subset_filter _ (subset_univ S))).trans (right r).le
  have oddSize : 0 < (hits r₀).card ∧ ((hits r₀).card = 1 ∨ (hits r₀).card = 3) := by
    obtain ⟨k, hk⟩ := odd
    change (hits r₀).card = 2 * k + 1 at hk
    have h := bound r₀
    omega
  obtain ⟨w, hw⟩ := card_pos.mp oddSize.1
  let z : S := ⟨w, (mem_filter.mp hw).1⟩
  let pairs (r : R) := if r = r₀ then (hits r).erase w else hits r
  have included (r : R) : pairs r ⊆ hits r := by
    by_cases h : r = r₀
    · simpa only [pairs, if_pos h] using (erase_subset w (hits r))
    · simp [pairs, h]
  have pairSize (r : R) (hn : (pairs r).Nonempty) : (pairs r).card = 2 := by
    by_cases h : r = r₀
    · subst r
      have hp := card_pos.mpr hn
      simp only [pairs, if_pos rfl, card_erase_of_mem hw] at hp ⊢
      have h := oddSize.2
      omega
    · have ne : (hits r).Nonempty := by simpa only [pairs, if_neg h] using hn
      simpa only [pairs, if_neg h] using card_two_of_even _ ne (bound r) (even r h)
  obtain ⟨Q, count, lift⟩ := contract_pairs rel no4 S pairs included pairSize
  have pair_mem (x : S) (r : R) :
      x.val ∈ pairs r ↔ rel x.val r ∧ (r ≠ r₀ ∨ x.val ≠ w) := by
    by_cases h : r = r₀ <;> simp [pairs, hits, h, x.property, and_comm]
  have countedRoot : univ.filter (fun r => z.val ∈ pairs r) =
      (univ.filter (rel w)).erase r₀ := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_erase, pair_mem]
    simp [z, and_comm]
  refine ⟨z, Q, ?_, ?_, lift⟩
  · rw [count, countedRoot, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩), left]
  · intro x hx
    have ne : x.val ≠ w := fun h => hx (Subtype.ext h)
    have counted : univ.filter (fun r => x.val ∈ pairs r) = univ.filter (rel x.val) := by
      ext r
      simp [pair_mem, ne]
    rw [count, counted, left]

end Erdos64Parity
