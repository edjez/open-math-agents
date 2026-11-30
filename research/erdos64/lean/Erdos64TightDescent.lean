import Erdos64Quantitative

namespace Erdos64TightDescent

open Finset SimpleGraph Erdos64Parity Erdos64Syndrome
open scoped symmDiff

universe u v

variable {L : Type u} {R : Type v}

private theorem singleton_syndrome [Fintype R] [DecidableEq L] (a : L → R → Prop)
    [DecidableRel a] (x : L) : syndrome a {x} = univ.filter (a x) := by
  ext r
  by_cases h : a x r <;> simp [syndrome, Finset.filter_singleton, h]

/-- The existing degree-two left vertex can be avoided if a singleton syndrome is needed. -/
private theorem nonempty_empty_or_singleton_avoiding [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (a : L → R → Prop) [DecidableRel a] (balanced : Fintype.card L = Fintype.card R)
    (x : L) (degree : ((univ : Finset R).filter (a x)).card = 2) :
    ∃ S : Finset L, S.Nonempty ∧ (syndrome a S = ∅ ∨ ∃ r, syndrome a S = {r} ∧ x ∉ S) := by
  have hzero : syndrome a ∅ = ∅ := by simp [syndrome]
  by_cases injective : Function.Injective (syndrome a)
  · have hcard : Fintype.card (Finset L) = Fintype.card (Finset R) := by simp [Fintype.card_finset, balanced]
    have surj := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨injective, hcard⟩).2
    obtain ⟨r, t, hrt, neighbors⟩ := Finset.card_eq_two.mp degree
    obtain ⟨S, hs⟩ := surj {r}
    obtain ⟨T, ht⟩ := surj {t}
    have sne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      intro h; rw [h, hzero] at hs; simp at hs)
    have tne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      intro h; rw [h, hzero] at ht; simp at ht)
    by_cases hxs : x ∈ S
    · refine ⟨T, tne, Or.inr ⟨t, ht, ?_⟩⟩
      intro hxt
      have eq : S ∆ T = {x} := injective (by
        rw [syndrome_symmDiff, hs, ht, singleton_syndrome, neighbors]
        rw [Finset.symmDiff_eq_union (by simpa using hrt)]
        simp)
      have mem : x ∈ S ∆ T := eq ▸ mem_singleton_self x
      simp [mem_symmDiff, hxs, hxt] at mem
    · exact ⟨S, sne, Or.inr ⟨r, hs, hxs⟩⟩
  · obtain ⟨S, T, he, hne⟩ := Function.not_injective_iff.mp injective
    exact ⟨S ∆ T, Finset.symmDiff_nonempty.mpr hne, Or.inl (by
      rw [syndrome_symmDiff, he, Finset.symmDiff_eq_empty])⟩

private theorem pow_le {k : ℕ} (hk : 2 ≤ k) : 3 ≤ 2^k :=
  (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)

private theorem lift_dyadic {X Y : Type*} {F : SimpleGraph X} {G : SimpleGraph Y}
    (lift : ∀ m, 3 ≤ m → cycleGraph m ⊑ F → cycleGraph (2*m) ⊑ G)
    (hc : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ F) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨k, hk, hkcyc⟩ := hc
  refine ⟨k+1, by omega, ?_⟩
  rw [pow_succ, Nat.mul_comm (2^k) 2]
  exact lift _ (pow_le hk) hkcyc

open Classical in
/-- A balanced bipartite incidence graph with one degree-two left vertex and right degrees
at most three reduces to an at-most-twice-as-large cubic graph on the left labels. -/
private theorem one_left_defect_cycle_of_cubic [Fintype L] [Fintype R]
    (a : L → R → Prop) [DecidableRel a] (balanced : Fintype.card L = Fintype.card R)
    (x : L) (degree : ((univ : Finset R).filter (a x)).card = 2)
    (left : ∀ y ≠ x, ((univ : Finset R).filter (a y)).card = 3)
    (right : ∀ r, ((univ : Finset L).filter (fun l => a l r)).card ≤ 3) {limit : ℕ}
    (hsize : 2 * Fintype.card L ≤ limit)
    (small : ∀ (W : Type u) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W ≤ limit → H.IsRegularOfDegree 3 → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ incidenceGraph a := by
  classical
  by_cases h4 : cycleGraph 4 ⊑ incidenceGraph a
  · exact ⟨2, le_rfl, h4⟩
  obtain ⟨S, hS, flags⟩ := nonempty_empty_or_singleton_avoiding a balanced x degree
  let hits (r : R) := S.filter (fun l => a l r)
  have hitsBound (r : R) : (hits r).card ≤ 3 :=
    (card_le_card (filter_subset_filter _ (subset_univ S))).trans (right r)
  have cardS : 2 * Fintype.card S ≤ limit := by
    rw [Fintype.card_coe]
    have h := card_le_card (subset_univ S)
    rw [card_univ] at h
    omega
  have finish (Q : SimpleGraph S) (z : S) (d : Q.degree z = 2)
      (reg : ∀ y ≠ z, Q.degree y = 3)
      (lift : ∀ m, 3 ≤ m → cycleGraph m ⊑ Q → cycleGraph (2*m) ⊑ incidenceGraph a) :
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ incidenceGraph a := by
    obtain ⟨H, hreg, hd⟩ := Erdos64Double.complete_defect Q z d reg
    let : Nonempty (S ⊕ S) := ⟨Sum.inl z⟩
    have ds : Fintype.card (S ⊕ S) ≤ limit := by rw [Fintype.card_sum]; omega
    obtain ⟨k, hk, hc⟩ := small (S ⊕ S) H ds hreg
    exact lift_dyadic lift ⟨k, hk, hd _ (pow_le hk) hc⟩
  have even_of_absent (r : R) (hr : r ∉ syndrome a S) : Even (hits r).card :=
    Nat.not_odd_iff_even.mp (fun h => hr (mem_filter.mpr ⟨mem_univ _, h⟩))
  rcases flags with empty | ⟨r₀, oddSet, omitX⟩
  · have two (r : R) (hr : (hits r).Nonempty) : (hits r).card = 2 :=
      card_two_of_even _ hr (hitsBound r) (even_of_absent r (by simp [empty]))
    obtain ⟨Q, count, lift⟩ := contract_pairs a h4 S hits (fun _ => Subset.rfl) two
    have original (y : S) : Q.degree y = ((univ : Finset R).filter (a y.val)).card := by
      rw [count]
      congr 1
      ext r
      simp [hits, y.property]
    by_cases xmem : x ∈ S
    · let z : S := ⟨x, xmem⟩
      have dz : Q.degree z = 2 := (original z).trans degree
      have reg (y : S) (hy : y ≠ z) : Q.degree y = 3 :=
        (original y).trans (left y.val (fun h => hy (Subtype.ext h)))
      exact finish Q z dz reg lift
    · let : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
      have reg (y : S) : Q.degree y = 3 :=
        (original y).trans (left y.val (fun h => xmem (h ▸ y.property)))
      exact lift_dyadic lift (small S Q (by omega) reg)
  · have odd : Odd (hits r₀).card := by
      have h : r₀ ∈ syndrome a S := by simp [oddSet]
      exact (mem_filter.mp h).2
    have oddSize : 0 < (hits r₀).card ∧ ((hits r₀).card = 1 ∨ (hits r₀).card = 3) := by
      have h := hitsBound r₀
      rw [Nat.odd_iff] at odd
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
        have he := even_of_absent r (by simpa [oddSet] using h)
        simpa only [pairs, if_neg h] using card_two_of_even _ ne (hitsBound r) he
    obtain ⟨Q, count, lift⟩ := contract_pairs a h4 S pairs included pairSize
    have pair_mem (y : S) (r : R) : y.val ∈ pairs r ↔ a y.val r ∧ (r ≠ r₀ ∨ y.val ≠ w) := by
      by_cases h : r = r₀ <;> simp [pairs, hits, h, y.property, and_comm]
    have original (y : S) : ((univ : Finset R).filter (a y.val)).card = 3 :=
      left _ (fun h => omitX (h ▸ y.property))
    have countedRoot : univ.filter (fun r => z.val ∈ pairs r) = (univ.filter (a w)).erase r₀ := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_erase, pair_mem]
      simp [z, and_comm]
    have dz : Q.degree z = 2 := by
      rw [count, countedRoot, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩)]
      exact congrArg (· - 1) (original z)
    have reg (y : S) (hy : y ≠ z) : Q.degree y = 3 := by
      have h : y.val ≠ w := fun e => hy (Subtype.ext e)
      rw [count, ← original y]
      congr 1
      ext r
      simp [pair_mem, h]
    exact finish Q z dz reg lift

private theorem cover_avoids [DecidableEq R] (a : L → R → Prop) [DecidableRel a]
    (T : Finset L) (r : R) (cover : ∀ q, (T.filter (fun x => a x q)).card = if q = r then 0 else 1)
    {x : L} (hx : x ∈ T) : ¬a x r := by
  have h : (T.filter (fun x => a x r)).card = 0 := by simpa using cover r
  exact (filter_eq_empty_iff.mp (card_eq_zero.mp h)) hx

private theorem cover_unique [DecidableEq R] (a : L → R → Prop) [DecidableRel a]
    (T : Finset L) (r : R) (cover : ∀ q, (T.filter (fun x => a x q)).card = if q = r then 0 else 1)
    {q : R} (hq : q ≠ r) : ∃! x, x ∈ T ∧ a x q := by
  have h : (T.filter (fun x => a x q)).card = 1 := by simpa [hq] using cover q
  obtain ⟨x, hx⟩ := card_eq_one.mp h
  have hx' (y : L) : y ∈ T ∧ a y q ↔ y = x := by
    simpa only [mem_filter, mem_singleton] using Finset.ext_iff.mp hx y
  exact ⟨x, (hx' x).mpr rfl, fun y hy => (hx' y).mp hy⟩

private theorem unique_common_neighbor (a : L → R → Prop)
    (no4 : ¬cycleGraph 4 ⊑ incidenceGraph a)
    {x y : L} (hxy : x ≠ y) {q s : R}
    (hxq : a x q) (hyq : a y q) (hxs : a x s) (hys : a y s) : q = s := by
  by_contra hne
  exact no4 (square_of_four (G := incidenceGraph a) (a := Sum.inl x) (b := Sum.inr q)
    (c := Sum.inl y) (d := Sum.inr s) hxq hyq hys hxs
    (fun e => hxy (Sum.inl.inj e)) (fun e => hne (Sum.inr.inj e)))

open Classical in
private theorem compare_cover_degree [Fintype R] [DecidableEq L] [DecidableEq R]
    (a : L → R → Prop) [DecidableRel a] (no4 : ¬cycleGraph 4 ⊑ incidenceGraph a)
    (T U : Finset L) (r s : R)
    (ct : ∀ q, (T.filter (fun x => a x q)).card = if q = r then 0 else 1)
    (cu : ∀ q, (U.filter (fun x => a x q)).card = if q = s then 0 else 1)
    (x : ↥(T \ U)) :
    ((univ : Finset ↥(U \ T)).filter (fun y => ∃ q, a x.val q ∧ a y.val q)).card =
      ((univ.filter (a x.val)).erase s).card := by
  have hx := mem_sdiff.mp x.property
  have mate (q : R) (hq : q ∈ (univ.filter (a x.val)).erase s) : ∃! y : ↥(U \ T), a y.val q := by
    have h := mem_erase.mp hq
    have ax := (mem_filter.mp h.2).2
    have hqr : q ≠ r := fun e => cover_avoids a T r ct hx.1 (e ▸ ax)
    obtain ⟨y, hy, uy⟩ := cover_unique a U s cu h.1
    have nyt : y ∉ T := by
      intro yt
      obtain ⟨z, hz, uz⟩ := cover_unique a T r ct hqr
      exact hx.2 ((uz x.val ⟨hx.1, ax⟩).trans (uz y ⟨yt, hy.2⟩).symm ▸ hy.1)
    exact ⟨⟨y, mem_sdiff.mpr ⟨hy.1, nyt⟩⟩, hy.2,
      fun y' hy' => Subtype.ext (uy y'.val ⟨(mem_sdiff.mp y'.prop).1, hy'⟩)⟩
  symm
  refine Finset.card_bij (fun q h => (mate q h).choose) ?_ ?_ ?_
  · intro q hq
    exact mem_filter.mpr ⟨mem_univ _, q, (mem_filter.mp (mem_erase.mp hq).2).2,
      (mate q hq).choose_spec.1⟩
  · intro q hq t ht eq
    have hq' := (mate q hq).choose_spec.1
    have ht' := (mate t ht).choose_spec.1
    have hne : x.val ≠ (mate q hq).choose.val := by
      intro he
      exact hx.2 (he ▸ (mem_sdiff.mp (mate q hq).choose.prop).1)
    exact unique_common_neighbor a no4 hne (mem_filter.mp (mem_erase.mp hq).2).2 hq'
      (mem_filter.mp (mem_erase.mp ht).2).2 (eq ▸ ht')
  · intro y hy
    obtain ⟨q, hxq, hyq⟩ := (mem_filter.mp hy).2
    have hne : q ≠ s := fun e => cover_avoids a U s cu (mem_sdiff.mp y.prop).1 (e ▸ hyq)
    let hq : q ∈ (univ.filter (a x.val)).erase s := mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, hxq⟩⟩
    exact ⟨q, hq, (mate q hq).unique (mate q hq).choose_spec.1 hyq⟩

theorem lift_edge_witnesses {X Y Z : Type*} {F : SimpleGraph X} {G : SimpleGraph Z}
    (front : X → Z) (back : Y → Z) (hf : Function.Injective front) (hb : Function.Injective back)
    (apart : ∀ x y, front x ≠ back y) (hit : X → Y → Prop)
    (edge : ∀ {x z}, F.Adj x z → ∃ y, hit x y ∧ hit z y)
    (atMost : ∀ {x z y}, F.Adj x z → hit x y → hit z y → ∀ w, hit w y → w = x ∨ w = z)
    (adj : ∀ x y, hit x y → G.Adj (front x) (back y)) :
    ∀ m, 3 ≤ m → cycleGraph m ⊑ F → cycleGraph (2*m) ⊑ G := by
  intro m hm hc
  obtain ⟨c⟩ := hc
  let : NeZero m := ⟨by omega⟩
  have step (i : Fin m) : F.Adj (c i) (c (i+1)) := by
    apply c.toHom.map_rel'
    apply cycleGraph_adj'.mpr
    right
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)]
  choose mid hfirst hsecond using fun i => edge (step i)
  have midInj : Function.Injective mid := by
    intro i j e
    have contains (x : X) (hx : hit x (mid j)) : x = c i ∨ x = c (i+1) :=
      atMost (step i) (e ▸ hfirst i) (e ▸ hsecond i) x hx
    rcases contains (c j) (hfirst j) with e1 | e1
    · exact (c.injective e1).symm
    · have jnext : j = i+1 := c.injective e1
      rcases contains (c (j+1)) (hsecond j) with e2 | e2
      · have e3 : j+1 = i := c.injective e2
        have twozero : (1 : Fin m)+1 = 0 := add_left_cancel
          (show i+(1+1) = i+0 by rw [← add_assoc, ← jnext, e3, add_zero])
        have bad : (2 : ℕ) = 0 := by
          simpa only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (show 1 < m by omega),
            Nat.mod_eq_of_lt (show 1+1 < m by omega)] using congrArg Fin.val twozero
        exact (by decide : ¬ (2 : ℕ) = 0) bad |>.elim
      · exact (add_right_cancel (c.injective e2)).symm
  exact interleave_cycle G hm (fun i => front (c i)) (back ∘ mid)
    (hf.comp c.injective) (hb.comp midInj) (fun i j => apart (c i) (mid j))
    (fun i => adj _ _ (hfirst i)) (fun i => (adj _ _ (hsecond i)).symm)

open Classical in
private theorem cycle_from_two_exact_covers [Fintype R] [DecidableEq R]
    (a : L → R → Prop) [DecidableRel a] (no4 : ¬cycleGraph 4 ⊑ incidenceGraph a)
    (left : ∀ l, ((univ : Finset R).filter (a l)).card = 3)
    (T U : Finset L) (r s : R) (hrs : r ≠ s)
    (ct : ∀ q, (T.filter (fun x => a x q)).card = if q = r then 0 else 1)
    (cu : ∀ q, (U.filter (fun x => a x q)).card = if q = s then 0 else 1)
    (sizeEq : T.card = U.card) {limit : ℕ} (size : 2 * T.card ≤ limit)
    (small : ∀ (W : Type u) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W ≤ limit → H.IsRegularOfDegree 3 → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ incidenceGraph a := by
  classical
  let A := ↥(T \ U)
  let B := ↥(U \ T)
  let b (x : A) (y : B) : Prop := ∃ q, a x.val q ∧ a y.val q
  have hA (x : A) : ((univ : Finset B).filter (b x)).card = ((univ.filter (a x.val)).erase s).card :=
    compare_cover_degree a no4 T U r s ct cu x
  obtain ⟨x, hx, ux⟩ := cover_unique a T r ct hrs.symm
  let x₀ : A := ⟨x, mem_sdiff.mpr ⟨hx.1, fun h => cover_avoids a U s cu h hx.2⟩⟩
  have h₀ : ((univ : Finset B).filter (b x₀)).card = 2 := by
    rw [hA, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hx.2⟩), left]
  have hleft (y : A) (hy : y ≠ x₀) : ((univ : Finset B).filter (b y)).card = 3 := by
    have no : ¬a y.val s := fun h => hy (Subtype.ext (ux y.val ⟨(mem_sdiff.mp y.prop).1, h⟩))
    rw [hA, erase_eq_of_notMem (by simp [no]), left]
  have hright (y : B) : ((univ : Finset A).filter (fun x => b x y)).card ≤ 3 := by
    have he : ((univ : Finset A).filter (fun x => b x y)) =
        univ.filter (fun x => ∃ q, a y.val q ∧ a x.val q) := by
      ext x
      simp [b, and_comm]
    rw [he, compare_cover_degree a no4 U T s r cu ct y, ← left y.val]
    exact card_le_card (erase_subset _ _)
  have hcard : Fintype.card A = Fintype.card B := by
    change Fintype.card ↥(T \ U) = Fintype.card ↥(U \ T)
    rw [Fintype.card_coe, Fintype.card_coe]
    have hT := card_sdiff_add_card_inter T U
    have hU := card_sdiff_add_card_inter U T
    rw [inter_comm U T] at hU
    omega
  have hsize : 2 * Fintype.card A ≤ limit := by
    change 2 * Fintype.card ↥(T \ U) ≤ limit
    rw [Fintype.card_coe]
    have h := card_le_card (sdiff_subset (s := T) (t := U))
    omega
  have hf := one_left_defect_cycle_of_cubic b hcard x₀ h₀ hleft hright hsize small
  apply lift_dyadic ?_ hf
  let label : A ⊕ B → L := Sum.elim Subtype.val Subtype.val
  let hit (z : A ⊕ B) (q : R) := a (label z) q
  have injective : Function.Injective label := by
    intro z z' h
    cases z with
    | inl l =>
      cases z' with
      | inl l' => exact congrArg Sum.inl (Subtype.ext h)
      | inr y =>
        change l.val = y.val at h
        exact ((mem_sdiff.mp y.prop).2 (h ▸ (mem_sdiff.mp l.prop).1)).elim
    | inr y =>
      cases z' with
      | inl l =>
        change y.val = l.val at h
        exact ((mem_sdiff.mp l.prop).2 (h ▸ (mem_sdiff.mp y.prop).1)).elim
      | inr y' => exact congrArg Sum.inr (Subtype.ext h)
  have lUnique {l l' : A} {q : R} (hl : a l.val q) (hl' : a l'.val q) : l = l' := by
    have hq : q ≠ r := fun e => cover_avoids a T r ct (mem_sdiff.mp l.prop).1 (e ▸ hl)
    obtain ⟨z, hz, uz⟩ := cover_unique a T r ct hq
    exact Subtype.ext ((uz l.val ⟨(mem_sdiff.mp l.prop).1, hl⟩).trans
      (uz l'.val ⟨(mem_sdiff.mp l'.prop).1, hl'⟩).symm)
  have rUnique {y y' : B} {q : R} (hy : a y.val q) (hy' : a y'.val q) : y = y' := by
    have hq : q ≠ s := fun e => cover_avoids a U s cu (mem_sdiff.mp y.prop).1 (e ▸ hy)
    obtain ⟨z, hz, uz⟩ := cover_unique a U s cu hq
    exact Subtype.ext ((uz y.val ⟨(mem_sdiff.mp y.prop).1, hy⟩).trans
      (uz y'.val ⟨(mem_sdiff.mp y'.prop).1, hy'⟩).symm)
  have hedge : ∀ {x y}, (incidenceGraph b).Adj x y → ∃ q, hit x q ∧ hit y q := by
    rintro (l | l) (y | y) h
    · exact h.elim
    · exact h
    · exact h.imp (fun _ hq => hq.symm)
    · exact h.elim
  have atMost : ∀ {x y q}, (incidenceGraph b).Adj x y → hit x q → hit y q →
      ∀ w, hit w q → w = x ∨ w = y := by
    rintro (l | l) (y | y) q hadj hl hy (w | w) hw
    · exact hadj.elim
    · exact hadj.elim
    · exact Or.inl (congrArg Sum.inl (lUnique hw hl))
    · exact Or.inr (congrArg Sum.inr (rUnique hw hy))
    · exact Or.inr (congrArg Sum.inl (lUnique hw hy))
    · exact Or.inl (congrArg Sum.inr (rUnique hw hl))
    · exact hadj.elim
    · exact hadj.elim
  exact lift_edge_witnesses (fun z => Sum.inl (label z)) Sum.inr
    (Sum.inl_injective.comp injective) Sum.inr_injective (fun _ _ h => by cases h)
    hit hedge atMost (fun _ _ h => h)

open Classical Erdos64Bipartition Erdos64Quantitative in
/-- Cubic verification through order 4t also verifies the next balanced bipartite order 6t+2. -/
theorem cubic_bipartite_at_tight_order {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (regular : G.IsRegularOfDegree 3) (bip : G.IsBipartite)
    {t : ℕ} (positive : 1 ≤ t) (order : Fintype.card V = 2 * (3*t+1))
    (small : ∀ (W : Type u) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W ≤ 4*t → H.IsRegularOfDegree 3 → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  by_cases h4 : cycleGraph 4 ⊑ G
  · exact ⟨2, le_rfl, h4⟩
  obtain ⟨P⟩ := exists_cubicBipartition bip regular
  let a := relation P.coloring
  have hL : Fintype.card (Left P.coloring) = 3*t+1 := by have h := P.cardVertices; omega
  have hR : Fintype.card (Right P.coloring) = 3*t+1 := P.cardEq.symm.trans hL
  have no4 : ¬cycleGraph 4 ⊑ incidenceGraph a := fun h => h4 (h.trans P.iso.isContained)
  have finish (hc : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ incidenceGraph a) :
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
    obtain ⟨k, hk, hkcyc⟩ := hc
    exact ⟨k, hk, hkcyc.trans P.iso.isContained⟩
  by_cases hi : Function.Injective (syndrome a)
  · by_cases smallSelection : ∃ (S : Finset (Left P.coloring)) (r : Right P.coloring),
        syndrome a S = {r} ∧ 2*S.card ≤ 4*t
    · obtain ⟨S, r, hr, hs⟩ := smallSelection
      have odd : Odd (S.filter (fun l => a l r)).card :=
        (mem_filter.mp (show r ∈ syndrome a S by simp [hr])).2
      have rest (z : Right P.coloring) (hne : z ≠ r) : Even (S.filter (fun l => a l z)).card := by
        apply Nat.not_odd_iff_even.mp
        intro h
        have hm : z ∈ syndrome a S := mem_filter.mpr ⟨mem_univ _, h⟩
        exact hne (by simpa [hr] using hm)
      obtain ⟨x, Q, degree, other, lift⟩ := contract_singleton_syndrome a P.leftDegree P.rightDegree
        no4 S r odd rest
      obtain ⟨H, hreg, project⟩ := Erdos64Double.complete_defect Q x degree other
      let : Nonempty (S ⊕ S) := ⟨Sum.inl x⟩
      have hsize : Fintype.card (S ⊕ S) ≤ 4*t := by rw [Fintype.card_sum, Fintype.card_coe]; omega
      obtain ⟨k, hk, found⟩ := small (S ⊕ S) H hsize hreg
      exact finish (lift_dyadic lift ⟨k, hk, project _ (pow_le hk) found⟩)
    · have hcards : Fintype.card (Finset (Left P.coloring)) = Fintype.card (Finset (Right P.coloring)) := by
        simp only [Fintype.card_finset, P.cardEq]
      have hs := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, hcards⟩).2
      have coverFor (r : Right P.coloring) : ∃ T : Finset (Left P.coloring), T.card = t ∧
          ∀ q, (T.filter (fun l => a l q)).card = if q = r then 0 else 1 := by
        obtain ⟨S, hS⟩ := hs {r}
        have big : 4*t < 2 * S.card := lt_of_not_ge (fun h => smallSelection ⟨S, r, hS, h⟩)
        have count := selected_card_bound a P.leftDegree P.rightDegree S
        have oddCard : (syndrome a S).card = 1 := by simp [hS]
        have chosenCard : S.card = 2*t+1 := by omega
        have saturated : 3 * S.card = 2 * Fintype.card (Right P.coloring) + (syndrome a S).card := by omega
        refine ⟨univ \ S, ?_, saturated_complement a P.leftDegree P.rightDegree S hS saturated⟩
        rw [card_sdiff_of_subset (subset_univ S), card_univ, hL, chosenCard]
        omega
      obtain ⟨r, s, hrs⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card (Right P.coloring) by omega)
      obtain ⟨T, hT, ct⟩ := coverFor r
      obtain ⟨U, hU, cu⟩ := coverFor s
      exact finish (cycle_from_two_exact_covers a no4 P.leftDegree T U r s hrs ct cu
        (hT.trans hU.symm) (by omega) small)
  · obtain ⟨S, T, he, hne⟩ := Function.not_injective_iff.mp hi
    let A := S ∆ T
    have hA : A.Nonempty := Finset.symmDiff_nonempty.mpr hne
    have empty : syndrome a A = ∅ := by
      rw [show A = S ∆ T from rfl, syndrome_symmDiff, he, Finset.symmDiff_eq_empty]
    let hits (r : Right P.coloring) := A.filter (fun l => a l r)
    have two (r : Right P.coloring) (hr : (hits r).Nonempty) : (hits r).card = 2 := by
      have bound : (hits r).card ≤ 3 := (card_le_card (filter_subset_filter _ (subset_univ A))).trans
        (P.rightDegree r).le
      have even : Even (hits r).card := Nat.not_odd_iff_even.mp (by
        intro odd
        have hr' : r ∈ syndrome a A := mem_filter.mpr ⟨mem_univ _, odd⟩
        simp [empty] at hr')
      exact card_two_of_even _ hr bound even
    obtain ⟨Q, count, lift⟩ := contract_pairs a no4 A hits (fun _ => Subset.rfl) two
    have reg (l : A) : Q.degree l = 3 := by
      rw [count, ← P.leftDegree l.val]
      congr 1
      ext r
      simp [a, hits, l.property]
    let : Nonempty A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
    have bound := Fintype.card_le_of_injective (fun x : A => x.val) Subtype.val_injective
    exact finish (lift_dyadic lift (small A Q (by omega) reg))

/-- Cubic verification through order 4t gives cubic bipartite verification through order 6t+2. -/
theorem cubic_bipartite_through_tight_order {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (regular : G.IsRegularOfDegree 3) (bip : G.IsBipartite)
    {t : ℕ} (positive : 1 ≤ t) (order : Fintype.card V ≤ 6*t+2)
    (small : ∀ (W : Type u) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W ≤ 4*t → H.IsRegularOfDegree 3 → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases lower : Fintype.card V ≤ 6*t+1
  · exact Erdos64Quantitative.cubic_bipartite_of_cubic_through G regular bip (by omega) small
  · exact cubic_bipartite_at_tight_order G regular bip positive (by omega) small

/-- The exact-cover boundary case extends the conditional order bound from 72 to 74. -/
theorem cubic_bipartite_through_74_of_cubic_through_48 {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (regular : G.IsRegularOfDegree 3) (bip : G.IsBipartite)
    (order : Fintype.card V ≤ 74)
    (small : ∀ (W : Type u) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W ≤ 48 → H.IsRegularOfDegree 3 → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G :=
  cubic_bipartite_through_tight_order G regular bip (t := 12) (by decide) order small

end Erdos64TightDescent
