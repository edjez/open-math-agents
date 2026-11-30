import Erdos64Parity

namespace Erdos64BipartiteProjection

open SimpleGraph Finset

universe u

open Classical in
/-- Join two copies across the deficient vertex. The joining edge belongs to no cycle. -/
private theorem double_min_defect {X : Type u} [Fintype X] (Q : SimpleGraph X)
    [DecidableRel Q.Adj] (a : X) (ha : 2 ≤ Q.degree a) (other : ∀ x ≠ a, 3 ≤ Q.degree x) :
    ∃ H : SimpleGraph (X ⊕ X), (∀ x, 3 ≤ H.degree x) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph m ⊑ Q := by
  classical
  let H : SimpleGraph (X ⊕ X) := {
    Adj := fun x y => match x, y with
      | .inl u, .inl v | .inr u, .inr v => Q.Adj u v
      | .inl u, .inr v | .inr u, .inl v => u = a ∧ v = a
    symm := ⟨by intro x y h; cases x <;> cases y <;> simp_all [Q.adj_comm]⟩
    loopless := ⟨by intro x; cases x <;> exact Q.loopless.irrefl _⟩ }
  refine ⟨H, ?_, ?_⟩
  · have side (u : X) : H.neighborFinset (.inl u) =
        (Q.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (if u = a then {Sum.inr a} else ∅) := by
      ext (v | v) <;> by_cases h : u = a <;> simp [h, mem_neighborFinset, H, eq_comm]
    have side' (u : X) : H.neighborFinset (.inr u) =
        (Q.neighborFinset u).map ⟨Sum.inr, Sum.inr_injective⟩ ∪
          (if u = a then {Sum.inl a} else ∅) := by
      ext (v | v) <;> by_cases h : u = a <;> simp [h, mem_neighborFinset, H, eq_comm]
    intro x
    rw [← card_neighborFinset_eq_degree]
    cases x with
    | inl u =>
      rw [side]
      by_cases hu : u = a
      · subst u; simpa using Nat.succ_le_succ ha
      · simpa [hu] using other u hu
    | inr u =>
      rw [side']
      by_cases hu : u = a
      · subst u; simpa using Nat.succ_le_succ ha
      · simpa [hu] using other u hu
  intro m hm contained
  obtain ⟨start, c, hc, hlen⟩ := (cycleGraph_isContained_iff hm).mp contained
  let bridge : Sym2 (X ⊕ X) := s(Sum.inl a, Sum.inr a)
  have sameSide : ∀ {x y : X ⊕ X} (w : H.Walk x y), bridge ∉ w.edges → x.isLeft = y.isLeft := by
    intro x y w
    induction w with
    | nil => intro _; rfl
    | @cons x y z hxy w ih =>
      intro h
      have h₁ : s(x,y) ≠ bridge := fun e => h (by simp [e])
      have h₂ : bridge ∉ w.edges := fun e => h (by simp [e])
      have hs : x.isLeft = y.isLeft := by
        cases x <;> cases y
        · rfl
        · obtain ⟨rfl,rfl⟩ := hxy; exact (h₁ rfl).elim
        · obtain ⟨rfl,rfl⟩ := hxy; exact (h₁ Sym2.eq_swap).elim
        · rfl
      exact hs.trans (ih h₂)
  have hb : H.IsBridge bridge := by
    apply isBridge_iff_forall_walk_mem_edges.mpr
    intro w
    by_contra nh
    have eq := sameSide w nh
    simp at eq
  have avoided := hb.notMem_edges_of_isCycle hc
  let U : SimpleGraph (X ⊕ X) := Q.sum Q
  have inside (e : Sym2 (X ⊕ X)) (he : e ∈ c.edges) : e ∈ U.edgeSet := by
    have old := c.edges_subset_edgeSet he
    have diff : e ≠ bridge := fun h => avoided (h ▸ he)
    induction e using Sym2.inductionOn with
    | hf x y =>
      cases x <;> cases y
      · exact old
      · obtain ⟨rfl,rfl⟩ := old; exact (diff rfl).elim
      · obtain ⟨rfl,rfl⟩ := old; exact (diff Sym2.eq_swap).elim
      · exact old
  let collapse : X ⊕ X → X := Sum.elim id id
  let fold : U →g Q := ⟨collapse, by
    rintro (x | x) (y | y) h
    · exact h
    · cases h
    · cases h
    · exact h⟩
  let d := (c.transfer U inside).map fold
  have hl : d.length = m := by simpa [d] using hlen
  have hs (x : X ⊕ X) (hx : x ∈ c.support) : start.isLeft = x.isLeft :=
    sameSide (c.takeUntil x hx) (fun e => avoided (c.edges_takeUntil_subset_edges hx e))
  have hn : d.support.tail.Nodup := by
    rw [show d.support = c.support.map collapse by simp [d, fold], ← List.map_tail]
    apply (List.nodup_map_iff_inj_on hc.support_nodup).mpr
    intro x hx y hy he
    have side := (hs x (List.mem_of_mem_tail hx)).symm.trans (hs y (List.mem_of_mem_tail hy))
    cases x <;> cases y <;> simp_all [collapse]
  have hdc : d.IsCycle := by
    have dnil : ¬d.Nil := by
      intro h
      have hz : d.length = 0 := by rw [h.eq_nil]; rfl
      omega
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, hl ▸ hm⟩
    rw [Walk.isPath_def, d.support_tail_of_not_nil dnil]
    exact hn
  exact (cycleGraph_isContained_iff hm).mpr ⟨_, d, hdc, hl⟩

open Classical in
private theorem complete_or_keep {X : Type u} [Fintype X] (Q : SimpleGraph X)
    (a : X) (ha : 2 ≤ Q.degree a) (other : ∀ x ≠ a, 3 ≤ Q.degree x) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W), Nonempty W ∧
      (∀ w, 3 ≤ H.degree w) ∧ Fintype.card W ≤ 2 * Fintype.card X ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph m ⊑ Q := by
  by_cases h : 3 ≤ Q.degree a
  · refine ⟨X, inferInstance, Q, ⟨a⟩, ?_, by omega, fun _ _ h => h⟩
    intro x
    by_cases hx : x = a
    · exact hx.symm ▸ h
    · exact other x hx
  · obtain ⟨H, hd, lift⟩ := double_min_defect Q a ha other
    exact ⟨X ⊕ X, inferInstance, H, ⟨Sum.inl a⟩, hd, by rw [Fintype.card_sum]; omega, lift⟩

open Classical in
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

open Classical in
private theorem repair_min_defect {X : Type u} [Fintype X] (Q : SimpleGraph X)
    (a : X) (ha : 0 < Q.degree a) (other : ∀ x ≠ a, 3 ≤ Q.degree x) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W), Nonempty W ∧
      (∀ w, 3 ≤ H.degree w) ∧ Fintype.card W ≤ 2 * Fintype.card X ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph m ⊑ Q := by
  classical
  by_cases hd : 2 ≤ Q.degree a
  · exact complete_or_keep Q a hd other
  have one : Q.degree a = 1 := by omega
  obtain ⟨y, adj, unique⟩ := Q.degree_eq_one_iff_existsUnique_adj.mp one
  let S : Set X := {z | z ≠ a}
  let b : S := ⟨y, adj.ne.symm⟩
  let Q' := Q.induce S
  have bdegree : 2 ≤ Q'.degree b := by
    change 2 ≤ (Q.induce {z | z ≠ a}).degree b
    rw [degree_remove_vertex Q a b, if_pos adj.symm]
    have h := other y adj.ne.symm
    change 2 ≤ Q.degree y - 1
    omega
  have hnormal (w : S) (hw : w ≠ b) : 3 ≤ Q'.degree w := by
    have hnot : ¬Q.Adj w.val a := fun h => hw (Subtype.ext (unique _ h.symm))
    change 3 ≤ (Q.induce {z | z ≠ a}).degree w
    rw [degree_remove_vertex Q a w, if_neg hnot]
    exact other w.val w.prop
  obtain ⟨W, inst, H, ne, h, size, lift⟩ := complete_or_keep Q' b bdegree hnormal
  have bound : Fintype.card S ≤ Fintype.card X :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  refine ⟨W, inst, H, ne, h, ?_, ?_⟩
  · let := inst
    omega
  · exact fun m hm h => (lift m hm h).trans (SimpleGraph.Embedding.induce S).isContained

open Classical in
/-- Nontrivial pairs of selected incidences contract to a smaller graph of minimum degree
at least three, allowing one selected left degree to be less than three. -/
theorem project_pairs {V L R : Type u} [Fintype V] [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V) (apart : ∀ l r, front l ≠ back r)
    (balance : Fintype.card L ≤ Fintype.card R) (three : 3 ≤ Fintype.card L)
    (a : L) (pairs : R → Finset L) (somePair : ∃ r, (pairs r).Nonempty)
    (adj : ∀ r l, l ∈ pairs r → G.Adj (front l) (back r))
    (pairSize : ∀ r, (pairs r).Nonempty → (pairs r).card = 2)
    (leftDegrees : ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d)
    (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W), Nonempty W ∧
      (∀ w, 3 ≤ H.degree w) ∧ Fintype.card W < Fintype.card V ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  let rel (l : L) (r : R) := G.Adj (front l) (back r)
  let f : L ⊕ R → V := Sum.elim front back
  have injective : Function.Injective f := by
    rintro (l | r) (l' | r') h
    · exact congrArg Sum.inl (front.injective h)
    · exact (apart l r' h).elim
    · exact (apart l' r h.symm).elim
    · exact congrArg Sum.inr (back.injective h)
  have sides : Fintype.card L + Fintype.card R ≤ Fintype.card V := by
    simpa only [Fintype.card_sum] using Fintype.card_le_of_injective f injective
  let hom : Erdos64Parity.incidenceGraph rel →g G := ⟨f, by
    rintro (l | r) (l' | r') h
    · exact h.elim
    · exact h
    · exact (show G.Adj (front l') (back r) from h).symm
    · exact h.elim⟩
  have contained : Erdos64Parity.incidenceGraph rel ⊑ G := ⟨hom.toCopy injective⟩
  have no4' : ¬cycleGraph 4 ⊑ Erdos64Parity.incidenceGraph rel := fun h => no4 (h.trans contained)
  let d (l : L) := (univ.filter (fun r => l ∈ pairs r)).card
  let S : Finset L := univ.filter (fun l => 0 < d l)
  have memS {l : L} {r : R} (hl : l ∈ pairs r) : l ∈ S :=
    mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hl⟩⟩⟩
  have included (r : R) : pairs r ⊆ S.filter (fun l => rel l r) :=
    fun l hl => mem_filter.mpr ⟨memS hl, adj r l hl⟩
  obtain ⟨Q, count, lift⟩ := Erdos64Parity.contract_pairs rel no4' S pairs included pairSize
  have positive (l : S) : 0 < Q.degree l := (count l).symm ▸ (mem_filter.mp l.prop).2
  have other (l : S) (h : l.val ≠ a) : 3 ≤ Q.degree l := by
    rcases leftDegrees l.val h with hz | h3
    · have hpos := positive l
      rw [count] at hpos
      omega
    · exact (count l).symm ▸ h3
  have liftQ (m : ℕ) (hm : 3 ≤ m) (h : cycleGraph m ⊑ Q) : cycleGraph (2*m) ⊑ G :=
    (lift m hm h).trans contained
  have subCard : Fintype.card S ≤ Fintype.card L :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hS : Nonempty S := by
    obtain ⟨r, l, hl⟩ := somePair
    exact ⟨⟨l, memS hl⟩⟩
  by_cases ha : a ∈ S
  · let z : S := ⟨a, ha⟩
    have normal (l : S) (h : l ≠ z) : 3 ≤ Q.degree l := other l (fun e => h (Subtype.ext e))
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
    have lower : 3 * (Fintype.card S - 1) + 1 ≤ (∑ l : S, Q.degree l) := by
      have le : (∑ _l ∈ (univ : Finset S).erase z, 3) ≤ ∑ l ∈ (univ : Finset S).erase z, Q.degree l :=
        sum_le_sum (fun l hl => normal l (mem_erase.mp hl).1)
      have hsum : (∑ l ∈ (univ : Finset S).erase z, Q.degree l) + Q.degree z = ∑ l : S, Q.degree l :=
        sum_erase_add _ _ (mem_univ z)
      have hc : (∑ _l ∈ (univ : Finset S).erase z, 3) = 3 * (Fintype.card S - 1) := by
        simp [Nat.mul_comm]
      have hz := positive z
      omega
    have less : 2 * Fintype.card S < Fintype.card V := by
      by_cases eq : Fintype.card L = Fintype.card R
      · omega
      · omega
    obtain ⟨W, fin, H, ne, reg, size, project⟩ := repair_min_defect Q z (positive z) normal
    exact ⟨W, fin, H, ne, reg, size.trans_lt less, fun m hm h => liftQ m hm (project m hm h)⟩
  · have reg (l : S) : 3 ≤ Q.degree l := other l (fun e => ha (e ▸ l.prop))
    exact ⟨S, inferInstance, Q, hS, reg, by omega, liftQ⟩

end Erdos64BipartiteProjection
