import Erdos64ApexPairs
import Erdos64TwoCore

/-! Project a graph whose deletion of one vertex admits a proper two-coloring. -/

namespace Erdos64ApexProjection
open Finset SimpleGraph
open scoped Classical
universe u

/-- Select a two-defect projection using any finite supplier budget. -/
theorem project_two_exempt_budget {V L R : Type u} [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V) (apart : ∀ l r, front l ≠ back r)
    (N : R → Finset L) (adjacent : ∀ r l, l ∈ N r → G.Adj (front l) (back r))
    (minimum : ∀ r, 3 ≤ (N r).card) (balance : Fintype.card L ≤ Fintype.card R + 1)
    (u v : L) (different : u ≠ v) (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (M : Finset W),
      3 ≤ Fintype.card W ∧ 3 * Fintype.card W ≤ 2 * Fintype.card R + 2 ∧ M.card ≤ 2 ∧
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
  have edges : Q.edgeFinset.card ≤ Fintype.card R := by
    rw [Q.sum_degrees_eq_twice_card_edges] at total
    omega
  obtain ⟨W,fw,H,dh,Z,large',size,marks,two,reg,contained⟩ :=
    Erdos64TwoCore.two_core_edge_bound Q M large low normal (Fintype.card R) edges
  exact ⟨W,fw,H,dh,Z,large',size,marks,two,reg,
    fun m hm hc => lift m hm (hc.trans contained)⟩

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
  obtain ⟨W,fw,H,dh,M,large,bound,marks,low,ordinary,lift⟩ :=
    project_two_exempt_budget G front back apart N adjacent minimum balance u v different no4
  exact ⟨W,fw,H,dh,M,large,by omega,marks,low,ordinary,lift⟩

/-- Deleting one vertex to make a graph bipartite gives a two-defect projection
on at most (2 floor((|V|-1)/2) + 2)/3 vertices. Every cycle doubles in the host. -/
theorem apex_projection_budget {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (minimum : ∀ v, 3 ≤ G.degree v)
    (bip : (G.induce {x | x ≠ z}).IsBipartite) (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (M : Finset W),
      3 ≤ Fintype.card W ∧ 3 * Fintype.card W ≤ 2 * ((Fintype.card V - 1) / 2) + 2 ∧ M.card ≤ 2 ∧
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
  obtain ⟨W,fw,H,dh,M,large,bound,marks,low,ordinary,lift⟩ :=
    project_two_exempt_budget G front ((Function.Embedding.subtype _).trans back)
    (fun l r => apart l r.val) (fun r : U => N r.val)
    (fun _ _ h => (mem_filter.mp h).2) (fun r => enough r.val) (by omega)
    (Sum.inr ()) (Sum.inl hasB.some) (by simp) no4
  exact ⟨W,fw,H,dh,M,large,by omega,marks,low,ordinary,lift⟩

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
  obtain ⟨W,fw,H,dh,M,large,bound,marks,low,ordinary,lift⟩ :=
    apex_projection_budget G z minimum bip no4
  exact ⟨W,fw,H,dh,M,large,by omega,marks,low,ordinary,lift⟩

/-- A dyadic cycle in the auxiliary finite family gives one in the apex graph. -/
theorem apex_dyadic_of_two_defects_21 {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (minimum : ∀ v, 3 ≤ G.degree v) (size : Fintype.card V ≤ 64)
    (bip : (G.induce {x | x ≠ z}).IsBipartite)
    (finiteCase : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (M : Finset W),
      3 ≤ Fintype.card W → Fintype.card W ≤ 21 → M.card ≤ 2 →
      (∀ w, 2 ≤ H.degree w) → (∀ w ∉ M, 3 ≤ H.degree w) → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ (k : ℕ) (v : V) (q : G.Walk v v), 2 ≤ k ∧ q.IsCycle ∧ q.length = 2^k := by
  classical
  have dyad : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
    by_cases four : cycleGraph 4 ⊑ G
    · exact ⟨2, le_rfl, four⟩
    obtain ⟨W, fw, H, dh, M, large, small, cap, low, away, lift⟩ :=
      apex_projection_64 G z minimum size bip four
    obtain ⟨k, hk, h⟩ := finiteCase W H M large small cap low away
    refine ⟨k+1, by omega, ?_⟩
    rw [pow_succ, Nat.mul_comm]
    exact lift _ ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)) h
  obtain ⟨k, hk, h⟩ := dyad
  obtain ⟨v,q,hq,len⟩ := (cycleGraph_isContained_iff
    ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk))).mp h
  exact ⟨k,v,q,hk,hq,len⟩

/-- A two-defect census through L gives an apex theorem through twice
the integer part of 3L/2, plus two. -/
theorem apex_dyadic_of_two_defect_bound {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V) (minimum : ∀ v, 3 ≤ G.degree v) (L : ℕ)
    (size : Fintype.card V ≤ 2 * (3 * L / 2) + 2)
    (bip : (G.induce {x | x ≠ z}).IsBipartite)
    (finiteCase : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (M : Finset W),
      3 ≤ Fintype.card W → Fintype.card W ≤ L → M.card ≤ 2 →
      (∀ w, 2 ≤ H.degree w) → (∀ w ∉ M, 3 ≤ H.degree w) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases four : cycleGraph 4 ⊑ G
  · exact ⟨2,le_rfl,four⟩
  obtain ⟨W,fw,H,dh,M,large,bound,marks,low,ordinary,lift⟩ :=
    apex_projection_budget G z minimum bip four
  obtain ⟨k,hk,h⟩ := finiteCase W H M large (by omega) marks low ordinary
  refine ⟨k+1,by omega,?_⟩
  rw [pow_succ, Nat.mul_comm]
  exact lift _ ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)) h

end Erdos64ApexProjection
