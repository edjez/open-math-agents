import Erdos64Parity
import Erdos64Polynomial
import Erdos64Majority

/-! Edge and excess bounds for polynomial contractions of finite bipartite graphs. -/

namespace Erdos64BipartiteBudget

open Finset SimpleGraph
open scoped Classical
universe u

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

/-- Each supplier contributes at most one projected edge, including after leaf removal. -/
theorem contract_budget {V L R : Type u} [Fintype V] [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V) (apart : ∀ l r, front l ≠ back r)
    (a : L) (pairs : R → Finset L) (somePair : ∃ r, (pairs r).Nonempty)
    (adj : ∀ r l, l ∈ pairs r → G.Adj (front l) (back r))
    (pairSize : ∀ r, (pairs r).Nonempty → (pairs r).card = 2)
    (leftDegrees : ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d)
    (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (z : W),
      H.edgeFinset.card ≤ Fintype.card R ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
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
  have edgeBound : Q.edgeFinset.card ≤ Fintype.card R := by
    rw [Q.sum_degrees_eq_twice_card_edges] at total
    omega
  by_cases enough : 2 ≤ Q.degree z
  · exact ⟨S, inferInstance, Q, inferInstance, z, edgeBound, enough, normal, lift⟩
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
  have embed := SimpleGraph.Embedding.induce (G := Q) U
  have edgeCount := Fintype.card_le_of_embedding embed.toCopy.mapEdgeSet
  rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeSet] at edgeCount
  exact ⟨U, inferInstance, H, inferInstance, b, edgeCount.trans edgeBound, atMark, away,
    fun m hm h => lift m hm (h.trans (SimpleGraph.Embedding.induce U).isContained)⟩


/-- A proper two-coloring yields a one-defect projection with at most half as many
edges as there are ambient vertices. All cycles lift to twice their lengths. -/
theorem project_of_coloring {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (color : G.Coloring Bool) (minimum : ∀ v, 3 ≤ G.degree v)
    (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (z : W),
      H.edgeFinset.card ≤ Fintype.card V / 2 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
      ∀ k, 3 ≤ k → cycleGraph k ⊑ H → cycleGraph (2*k) ⊑ G := by
  classical
  let R (b : Bool) := {v : V // color v = b}
  let L (b : Bool) := {v : V // color v ≠ b}
  obtain ⟨b, balance⟩ : ∃ b, Fintype.card (L b) ≤ Fintype.card (R b) := by
    by_cases h : Fintype.card (L false) ≤ Fintype.card (R false)
    · exact ⟨false,h⟩
    · refine ⟨true,?_⟩
      change Fintype.card {v : V // color v ≠ true} ≤ Fintype.card {v : V // color v = true}
      change ¬Fintype.card {v : V // color v ≠ false} ≤ Fintype.card {v : V // color v = false} at h
      simpa only [Bool.not_eq_true, Bool.not_eq_false] using (Nat.le_of_not_ge h)
  have total : Fintype.card (R b) + Fintype.card (L b) = Fintype.card V :=
    (Fintype.card_sum ..).symm.trans (Fintype.card_congr (Equiv.sumCompl (fun v => color v = b)))
  let A : Set V := {v | color v = b}
  have choices (r : R b) : ∃ t : Fin 3 ↪ L b, ∀ i, G.Adj (t i).val r.val :=
    Erdos64Majority.triple_across_cut G A r (minimum r.val)
      (fun v edge same => color.valid edge (r.prop.trans same.symm))
  choose triple permitted using choices
  obtain ⟨U, _, count⟩ := exists_subset_card_eq (s := (univ : Finset (R b)))
    (n := Fintype.card (L b)) (by simpa using balance)
  have rows := (Fintype.card_coe U).trans count
  have rs : Nonempty (R b) := by
    apply Fintype.card_pos_iff.mp
    have v := Fintype.card_pos (α := V)
    omega
  let : DecidableEq (L b) := Classical.decEq _
  let a : L b := triple rs.some 0
  obtain ⟨pairs, used, allow, two, degree⟩ := Erdos64Polynomial.exists_even_pairs_away_from
    (fun r : U => triple r.val) a (by omega)
  let front : L b ↪ V := Function.Embedding.subtype _
  let back : U ↪ V := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
  have apart (l : L b) (r : U) : front l ≠ back r :=
    fun e => l.prop ((congrArg color e).trans r.val.prop)
  obtain ⟨W, fw, H, dh, z, budget, low, away, lift⟩ :=
    contract_budget G front back apart a pairs used (fun r l h => by
      obtain ⟨i, _, e⟩ := mem_image.mp (allow r h)
      exact e ▸ permitted r.val i) two degree no4
  exact ⟨W, fw, H, dh, z, by omega, low, away, lift⟩

/-- At a true defect, the excess of all other degrees over three is determined exactly
by the order and size. The displayed equality avoids subtraction in the bound. -/
theorem sum_excess {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (z : W) (low : H.degree z = 2) (away : ∀ w ≠ z, 3 ≤ H.degree w) :
    3 * Fintype.card W + ∑ w, (H.degree w - 3) = 2 * H.edgeFinset.card + 1 := by
  classical
  have one (w : W) : 3 + (H.degree w - 3) = H.degree w + if w = z then 1 else 0 := by
    by_cases h : w = z
    · subst w; simp [low]
    · have := away w h
      simp [h]; omega
  have hs := sum_congr (s₁ := (univ : Finset W)) rfl (fun w _ => one w)
  simpa [sum_add_distrib, Nat.mul_comm, H.sum_degrees_eq_twice_card_edges] using hs


/-- An edge budget provides a transfer from a minimum-degree oracle and a separate
finite census for true defects, indexed by the total ordinary degree excess. -/
theorem bounded_cycle_of_budgets {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (color : G.Coloring Bool) (minimum : ∀ v, 3 ≤ G.degree v) (budget : ℕ)
    (size : Fintype.card V / 2 ≤ budget)
    (regular : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (_ : Nonempty W),
      3 * Fintype.card W ≤ 2 * budget → (∀ w, 3 ≤ H.degree w) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H)
    (defect : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
      H.degree z = 2 → (∀ w ≠ z, 3 ≤ H.degree w) →
      3 * Fintype.card W + ∑ w, (H.degree w - 3) ≤ 2 * budget + 1 →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ k : ℕ, 2 ≤ k ∧ (k = 2 ∨ 3 * 2^k ≤ 4*budget+2) ∧ cycleGraph (2^k) ⊑ G := by
  classical
  by_cases square : cycleGraph 4 ⊑ G
  · exact ⟨2, le_rfl, Or.inl rfl, square⟩
  obtain ⟨W, fw, H, dh, z, edges, low, away, lift⟩ := project_of_coloring G color minimum square
  have chosen : 3*Fintype.card W ≤ 2*budget+1 ∧ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H := by
    by_cases dz : H.degree z = 2
    · have eq := sum_excess H z dz away
      exact ⟨by omega, defect W H z dz away (by omega)⟩
    · have three (w : W) : 3 ≤ H.degree w := by
        by_cases eq : w = z
        · subst w; omega
        · exact away w eq
      have lim : 3 * Fintype.card W ≤ 2 * H.edgeFinset.card := calc
        _ = ∑ _w : W, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ w, H.degree w := sum_le_sum (fun w _ => three w)
        _ = _ := H.sum_degrees_eq_twice_card_edges
      exact ⟨by omega, regular W H ⟨z⟩ (by omega) three⟩
  obtain ⟨count,k,hk,h⟩ := chosen
  have cap : 2^k ≤ Fintype.card W := by
    obtain ⟨copy⟩ := h
    simpa using Fintype.card_le_of_injective copy copy.injective
  refine ⟨k+1, by omega, Or.inr (by rw [pow_succ]; omega), ?_⟩
  rw [pow_succ, Nat.mul_comm]
  exact lift _ ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)) h


theorem bipartite_of_budgets {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (color : G.Coloring Bool) (minimum : ∀ v, 3 ≤ G.degree v) (budget : ℕ)
    (size : Fintype.card V / 2 ≤ budget)
    (regular : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (_ : Nonempty W),
      3 * Fintype.card W ≤ 2 * budget → (∀ w, 3 ≤ H.degree w) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H)
    (defect : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
      H.degree z = 2 → (∀ w ≠ z, 3 ≤ H.degree w) →
      3 * Fintype.card W + ∑ w, (H.degree w - 3) ≤ 2 * budget + 1 →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨k,hk,_,h⟩ := bounded_cycle_of_budgets G color minimum budget size regular defect
  exact ⟨k,hk,h⟩

/-- Verification of the unrestricted one-defect family through order L gives every
bipartite graph of minimum degree three through order 2 floor((3 L + 1)/2) + 1. -/
theorem bipartite_of_near {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (color : G.Coloring Bool) (minimum : ∀ v, 3 ≤ G.degree v) (L : ℕ)
    (size : Fintype.card V ≤ 2 * ((3*L+1)/2) + 1)
    (near : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
      Fintype.card W ≤ L → 2 ≤ H.degree z → (∀ w ≠ z, 3 ≤ H.degree w) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  apply bipartite_of_budgets G color minimum ((3*L+1)/2) (by omega)
  · intro W _ H _ ne lim reg
    exact near W H ne.some (by omega) ((by decide : 2 ≤ 3).trans (reg _)) (fun w _ => reg w)
  · intro W _ H _ z dz away lim
    exact near W H z (by omega) dz.ge away

/-- The two boundary orders beyond a near-L census need only three units of excess
at L+1 and a purely cubic complement of the mark at L+2. In the range below 94,
all lifted cycles have lengths 4, 8, 16 or 32. -/
theorem bipartite_of_hybrid {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (color : G.Coloring Bool) (minimum : ∀ v, 3 ≤ G.degree v) (L : ℕ)
    (size : 2 * (Fintype.card V / 2) + 1 ≤ 3*(L+2)) (short : Fintype.card V ≤ 93)
    (near : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
      Fintype.card W ≤ L → 2 ≤ H.degree z → (∀ w ≠ z, 3 ≤ H.degree w) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H)
    (regular : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (_ : Nonempty W),
      Fintype.card W ≤ L+1 → (∀ w, 3 ≤ H.degree w) → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H)
    (edgeCase : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
      Fintype.card W = L+1 → H.degree z = 2 → (∀ w ≠ z, 3 ≤ H.degree w) →
      (∑ w, (H.degree w-3)) ≤ 3 → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H)
    (pure : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
      Fintype.card W = L+2 → H.degree z = 2 → (∀ w ≠ z, H.degree w = 3) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 5 ∧ cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨k,hk,limit,h⟩ := bounded_cycle_of_budgets G color minimum (Fintype.card V / 2) le_rfl
    (fun W _ H _ ne lim reg => regular W H ne (by omega) reg)
    (fun W _ H _ z dz away lim => by
      by_cases easy : Fintype.card W ≤ L
      · exact near W H z easy dz.ge away
      by_cases edge : Fintype.card W = L+1
      · exact edgeCase W H z edge dz away (by omega)
      apply pure W H z (by omega) dz
      intro w diff
      have le := single_le_sum (f := fun w => H.degree w - 3) (fun w _ => Nat.zero_le _) (mem_univ w)
      have ge := away w diff
      omega)
  refine ⟨k,hk,?_,h⟩
  rcases limit with rfl | limit
  · decide
  · by_contra! more
    have power : 64 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ k by omega)
    omega

/-- The order-81 specialization, stated for a bipartite graph and its minimum degree. -/
theorem bipartite_81_of_checks {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (bip : G.IsBipartite) (minimum : 3 ≤ G.minDegree)
    (size : Fintype.card V ≤ 81)
    (near : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
      Fintype.card W ≤ 25 → 2 ≤ H.degree z → (∀ w ≠ z, 3 ≤ H.degree w) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H)
    (regular : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (_ : Nonempty W),
      Fintype.card W ≤ 26 → (∀ w, 3 ≤ H.degree w) → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H)
    (edgeCase : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
      Fintype.card W = 26 → H.degree z = 2 → (∀ w ≠ z, 3 ≤ H.degree w) →
      (∑ w, (H.degree w-3)) ≤ 3 → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H)
    (pure : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
      Fintype.card W = 27 → H.degree z = 2 → (∀ w ≠ z, H.degree w = 3) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 5 ∧ cycleGraph (2^k) ⊑ G := by
  exact bipartite_of_hybrid G (bip.toColoring (by simp))
    (fun v => minimum.trans (G.minDegree_le_degree v)) 25 (by omega) (by omega)
    near regular edgeCase pure

end Erdos64BipartiteBudget
