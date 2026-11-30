import Mathlib

/-!
# The high-vertex contraction for Erdős Problem 64

The contraction and degree count follow Ducoffe and Dumitru, arXiv:2609.28594,
Lemma 3.5 and Theorem 3.7. Cycle lifting generalizes the equality-case construction
in the merged reduction Erdos64.erdos_64.R4.H1.R1.
-/

namespace Erdos64HighVertices

open SimpleGraph Finset
open scoped Classical

/-- A finite ring of distinct vertices gives a copy of the corresponding cycle. -/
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

/-- The contraction joins two high vertices with a common cubic neighbor. -/
theorem exists_high_graph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ Q : SimpleGraph {v : V // 3 < G.degree v}, ∀ x y,
      Q.Adj x y ↔ x ≠ y ∧ ∃ u : V, G.degree u = 3 ∧ G.Adj u x.val ∧ G.Adj u y.val := by
  let Q : SimpleGraph {v : V // 3 < G.degree v} := {
    Adj := fun x y => x ≠ y ∧ ∃ u : V, G.degree u = 3 ∧ G.Adj u x.val ∧ G.Adj u y.val
    symm := ⟨fun _ _ ⟨ne, u, deg, ux, uy⟩ => ⟨ne.symm, u, deg, uy, ux⟩⟩
    loopless := ⟨fun _ ⟨ne, _⟩ => ne rfl⟩
  }
  exact ⟨Q, fun _ _ => Iff.rfl⟩

/-- A cubic vertex with a cubic neighbor can meet at most two high vertices. -/
theorem highNeighbors_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (nbr : ∀ u, G.degree u = 3 → ∃ v, G.Adj u v ∧ G.degree v = 3)
    (u : V) (hu : G.degree u = 3) : ((G.neighborFinset u).filter (fun x => 3 < G.degree x)).card ≤ 2 := by
  obtain ⟨v, huv, hv⟩ := nbr u hu
  have hsub : ((G.neighborFinset u).filter (fun x => 3 < G.degree x)) ⊆ (G.neighborFinset u).erase v := by
    intro x hx
    obtain ⟨hux, hx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨fun e => by rw [e, hv] at hx; omega, hux⟩
  have h := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
    G.card_neighborFinset_eq_degree, hu] at h

/-- Every cycle in the high-vertex graph lifts to a cycle of twice its length. -/
theorem lift_high_cycle {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (htwo : ∀ u, G.degree u = 3 → ((G.neighborFinset u).filter (fun x => 3 < G.degree x)).card ≤ 2)
    (Q : SimpleGraph {v : V // 3 < G.degree v})
    (hQ : ∀ x y, Q.Adj x y ↔ x ≠ y ∧ ∃ u : V, G.degree u = 3 ∧ G.Adj u x.val ∧ G.Adj u y.val)
    {m : ℕ} (hm : 3 ≤ m) (hc : cycleGraph m ⊑ Q) : cycleGraph (2 * m) ⊑ G := by
  let H := Finset.univ.filter (fun v : V => 3 < G.degree v)
  have htwo' (u : V) (hu : G.degree u = 3) :
      (G.neighborFinset u ∩ H).card ≤ 2 := by
    have heq : G.neighborFinset u ∩ H = ((G.neighborFinset u).filter (fun x => 3 < G.degree x)) := by
      ext v
      simp [H]
    simpa only [heq] using htwo u hu
  obtain ⟨c⟩ := hc
  let : NeZero m := ⟨by omega⟩
  have hstep : ∀ i : Fin m, Q.Adj (c i) (c (i + 1)) := by
    intro i
    apply c.toHom.map_rel'
    apply cycleGraph_adj'.mpr
    right
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hmid_ex : ∀ i : Fin m, ∃ u : V, G.degree u = 3 ∧ G.Adj u (c i).1 ∧ G.Adj u (c (i + 1)).1 :=
    fun i => ((hQ _ _).mp (hstep i)).2
  let mid : Fin m → V := fun i => Classical.choose (hmid_ex i)
  have hmid_spec : ∀ i : Fin m, G.degree (mid i) = 3 ∧ G.Adj (mid i) (c i).1 ∧ G.Adj (mid i) (c (i + 1)).1 :=
    fun i => Classical.choose_spec (hmid_ex i)
  have hmid_inj : Function.Injective mid := by
    intro i j hij
    have hci_ne : (c i).1 ≠ (c (i + 1)).1 := fun h => (hstep i).ne (Subtype.ext h)
    have hsub : ({(c i).1, (c (i + 1)).1} : Finset V) ⊆ G.neighborFinset (mid i) ∩ H := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h <;> rw [h]
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hmid_spec i).2.1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c i).2⟩⟩
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hmid_spec i).2.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c (i + 1)).2⟩⟩
    have heq_set : ({(c i).1, (c (i + 1)).1} : Finset V) = G.neighborFinset (mid i) ∩ H :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_pair hci_ne]
        exact htwo' (mid i) (hmid_spec i).1)
    have hcj_mem : (c j).1 ∈ ({(c i).1, (c (i + 1)).1} : Finset V) := by
      rw [heq_set, hij]
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hmid_spec j).2.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c j).2⟩⟩
    have hcj1_mem : (c (j + 1)).1 ∈ ({(c i).1, (c (i + 1)).1} : Finset V) := by
      rw [heq_set, hij]
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hmid_spec j).2.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c (j + 1)).2⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcj_mem hcj1_mem
    rcases hcj_mem with h1 | h1
    · exact (c.injective (Subtype.ext h1)).symm
    · have hj1 : j = i + 1 := c.injective (Subtype.ext h1)
      rcases hcj1_mem with h2 | h2
      · have hj2 : j + 1 = i := c.injective (Subtype.ext h2)
        have h20 : (1 : Fin m) + 1 = 0 := by
          have hadd : i + (1 + 1) = i + 0 := by rw [← add_assoc, ← hj1, hj2, add_zero]
          exact add_left_cancel hadd
        have hv : ((1 : Fin m) + 1).val = 0 := congrArg Fin.val h20
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt (show 1 + 1 < m by omega)] at hv
        omega
      · have hj2 : j + 1 = i + 1 := c.injective (Subtype.ext h2)
        have h10 : (1 : Fin m) = 0 := by
          have : j + 1 = j + 0 := by rw [hj2, ← hj1, add_zero]
          exact add_left_cancel this
        have hv : (1 : Fin m).val = 0 := congrArg Fin.val h10
        rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega)] at hv
        omega
  let seq : ℕ → V := fun j =>
    let idx : Fin m := ⟨(j / 2) % m, Nat.mod_lt _ (by omega)⟩
    if j % 2 = 0 then (c idx).1 else mid idx
  let L : List V := (List.range (2 * m)).map seq
  have hL_len : L.length = 2 * m := by simp [L]
  have hL_nodup : L.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    simp only [seq] at hab
    split_ifs at hab with h1 h2
    · have hidx := c.injective (Subtype.ext hab)
      have hval := congrArg Fin.val hidx
      simp only [Nat.mod_eq_of_lt (show a / 2 < m by omega),
        Nat.mod_eq_of_lt (show b / 2 < m by omega)] at hval
      omega
    · have hdeg_a := (c ⟨(a / 2) % m, Nat.mod_lt _ (by omega)⟩).2
      have hdeg_b := (hmid_spec ⟨(b / 2) % m, Nat.mod_lt _ (by omega)⟩).1
      rw [hab] at hdeg_a; omega
    · have hdeg_a := (hmid_spec ⟨(a / 2) % m, Nat.mod_lt _ (by omega)⟩).1
      have hdeg_b := (c ⟨(b / 2) % m, Nat.mod_lt _ (by omega)⟩).2
      rw [hab] at hdeg_a; omega
    · have hidx := hmid_inj hab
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
      exact (hmid_spec _).2.1.symm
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
      exact (hmid_spec _).2.2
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
    exact (hmid_spec _).2.2
  have hcyc := cycle_of_ring G L (by omega) hL_nodup hL_chain hL_close
  exact hL_len ▸ hcyc

/-- If all smaller graphs of minimum degree three have a dyadic cycle, the
high-vertex graph of a counterexample has no subgraph of minimum degree three. -/
theorem high_subgraph_has_low_degree {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (cubic : ∃ u, G.degree u = 3)
    (htwo : ∀ u, G.degree u = 3 → ((G.neighborFinset u).filter (fun x => 3 < G.degree x)).card ≤ 2)
    (noCycle : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ G)
    (smaller : ∀ (W : Type) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q)
    (R : SimpleGraph {v : V // 3 < G.degree v})
    (hR : ∀ x y, R.Adj x y ↔ x ≠ y ∧ ∃ u : V, G.degree u = 3 ∧ G.Adj u x.val ∧ G.Adj u y.val)
    {W : Type} [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (subgraph : Q ⊑ R) : Q.minDegree ≤ 2 := by
  obtain ⟨u, hu⟩ := cubic
  have high_lt : Fintype.card {v : V // 3 < G.degree v} < Fintype.card V :=
    Fintype.card_subtype_lt (x := u) (by omega)
  have small : Fintype.card W < Fintype.card V := by
    obtain ⟨f⟩ := subgraph
    exact (Fintype.card_le_of_injective f f.injective).trans_lt high_lt
  by_contra! hmin
  obtain ⟨k, hk, hcycle⟩ := smaller W Q small (by omega)
  have hpow : 3 ≤ 2 ^ k := by
    exact (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
  have hlift := lift_high_cycle G htwo R hR hpow (hcycle.trans subgraph)
  apply noCycle (k + 1) (by omega)
  rwa [pow_succ, Nat.mul_comm]

/-- A graph with no subgraph of minimum degree three has at most 2n−3 edges
when it has at least two vertices. -/
theorem edge_bound_of_low_degree :
    ∀ (n : ℕ) (V : Type) [Fintype V] (Q : SimpleGraph V) [DecidableRel Q.Adj],
      Fintype.card V = n → 2 ≤ n →
      (∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
        K ⊑ Q → K.minDegree ≤ 2) → Q.edgeFinset.card ≤ 2 * n - 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V fin Q dec hcard hn low
    classical
    by_cases hsmall : n = 2
    · rw [hsmall] at hcard ⊢
      have h := Q.card_edgeFinset_le_card_choose_two
      rw [hcard] at h
      exact h
    let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hv⟩ := Q.exists_minimal_degree_vertex
    have hd : Q.degree v ≤ 2 := hv.ge.trans (low V Q IsContained.rfl)
    let S : Set V := {v}ᶜ
    let R := Q.induce S
    have cardS : Fintype.card S = n - 1 := by
      rw [Fintype.card_of_finset' (p := S) (univ.erase v) (by simp [S]),
        card_erase_of_mem (mem_univ v), card_univ, hcard]
    have eR : R ⊑ Q := ⟨(SimpleGraph.Embedding.induce S).toCopy⟩
    have hR := ih (n - 1) (by omega) S R cardS (by omega)
      (fun W _ K _ eK => low W K (eK.trans eR))
    have reduced : R.edgeFinset.card = Q.edgeFinset.card - Q.degree v := by
      change (Q.induce ({v} : Set V)ᶜ).edgeFinset.card = _
      rw [Q.card_edgeFinset_induce_compl_singleton, Q.card_edgeFinset_deleteIncidenceSet]
    omega

/-- Each cubic vertex with two high neighbors supplies a different edge of
the contraction whenever the original graph has no square. -/
theorem two_high_count_le_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (no4 : ¬ cycleGraph 4 ⊑ G)
    (Q : SimpleGraph {v : V // 3 < G.degree v}) [DecidableRel Q.Adj]
    (hQ : ∀ x y, Q.Adj x y ↔ x ≠ y ∧ ∃ u : V, G.degree u = 3 ∧ G.Adj u x.val ∧ G.Adj u y.val) :
    ((univ.filter (fun u : V => G.degree u = 3)).filter
      (fun u => ((G.neighborFinset u).filter (fun x => 3 < G.degree x)).card = 2)).card ≤ Q.edgeFinset.card := by
  classical
  let L₂ := (univ.filter (fun u : V => G.degree u = 3)).filter
    (fun u => ((G.neighborFinset u).filter (fun x => 3 < G.degree x)).card = 2)
  let H := {v : V // 3 < G.degree v}
  have neighbors (u : L₂) : ∃ a b : H, a ≠ b ∧ G.Adj u.val a.val ∧ G.Adj u.val b.val := by
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp u.property).2
    have ha : a ∈ ((G.neighborFinset u.val).filter (fun x => 3 < G.degree x)) := by rw [heq]; simp
    have hb : b ∈ ((G.neighborFinset u.val).filter (fun x => 3 < G.degree x)) := by rw [heq]; simp
    obtain ⟨haG, haH⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbG, hbH⟩ := Finset.mem_filter.mp hb
    exact ⟨⟨a, haH⟩, ⟨b, hbH⟩, fun h => hab (congrArg Subtype.val h),
      (G.mem_neighborFinset ..).mp haG, (G.mem_neighborFinset ..).mp hbG⟩
  choose a b hab ha hb using neighbors
  let f : L₂ → Q.edgeFinset := fun u =>
    ⟨s(a u, b u), mem_edgeFinset.mpr (Q.mem_edgeSet.mpr ((hQ _ _).mpr
      ⟨hab u, u.val, (Finset.mem_filter.mp (Finset.mem_filter.mp u.property).1).2, ha u, hb u⟩))⟩
  change L₂.card ≤ Q.edgeFinset.card
  apply Finset.card_le_card_of_injective (f := f)
  intro u v huv
  have hedge : s(a u, b u) = s(a v, b v) := congrArg Subtype.val huv
  by_contra! hne
  have hneVal : u.val ≠ v.val := fun h => hne (Subtype.ext h)
  have neAB : (a u).val ≠ (b u).val := fun h => hab u (Subtype.ext h)
  have ha' : G.Adj v.val (a u).val := by
    rcases Sym2.eq_iff.mp hedge with ⟨h, _⟩ | ⟨h, _⟩
    · simpa only [h] using ha v
    · simpa only [h] using hb v
  have hb' : G.Adj v.val (b u).val := by
    rcases Sym2.eq_iff.mp hedge with ⟨_, h⟩ | ⟨_, h⟩
    · simpa only [h] using hb v
    · simpa only [h] using ha v
  exact no4 (square_of_four (ha u).symm (hb u) hb'.symm ha' neAB hneVal)

/-- A square-free graph of minimum degree three with a vertex of degree at
least four has at least six vertices. -/
theorem six_le_card_of_high_vertex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmin : 3 ≤ G.minDegree) (no4 : ¬ cycleGraph 4 ⊑ G)
    (v : V) (hdv : 3 < G.degree v) : 6 ≤ Fintype.card V := by
  classical
  have neighbor_subset (x : V) : G.neighborFinset x ⊆ univ.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp hy).ne.symm, mem_univ y⟩
  have hle := card_le_card (neighbor_subset v)
  rw [G.card_neighborFinset_eq_degree, card_erase_of_mem (mem_univ v), card_univ] at hle
  by_contra! small
  have hv : G.neighborFinset v = univ.erase v := by
    apply eq_of_subset_of_card_le (neighbor_subset v)
    rw [G.card_neighborFinset_eq_degree, card_erase_of_mem (mem_univ v), card_univ]
    omega
  have allAdj (w : V) (hw : w ≠ v) : G.Adj v w := by
    apply (G.mem_neighborFinset ..).mp
    rw [hv]
    exact mem_erase.mpr ⟨hw, mem_univ w⟩
  have hnonempty : (G.neighborFinset v).Nonempty :=
    card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; omega)
  obtain ⟨a, ha⟩ := hnonempty
  have va := (G.mem_neighborFinset ..).mp ha
  have hga (x : V) : 2 < (G.neighborFinset x).card := by
    rw [G.card_neighborFinset_eq_degree]
    have h := hmin.trans (G.minDegree_le_degree x)
    omega
  obtain ⟨b, hb, hbv⟩ := Finset.exists_mem_ne (show 1 < (G.neighborFinset a).card by
    have := hga a; omega) v
  have ab := (G.mem_neighborFinset ..).mp hb
  have five : 1 < ((G.neighborFinset b).erase v).card := by
    rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr (allAdj b hbv).symm)]
    have := hga b
    omega
  obtain ⟨c, hc, hca⟩ := Finset.exists_mem_ne five a
  obtain ⟨hcv, hcG⟩ := mem_erase.mp hc
  exact no4 (square_of_four va ab ((G.mem_neighborFinset ..).mp hcG) (allAdj c hcv).symm
    hbv.symm hca.symm)

/-- The sharper degree count of Ducoffe and Dumitru. If a nonempty finite
graph is edge-minimal at minimum degree three and is a vertex-minimal
counterexample, at least two-thirds of its vertices plus one are cubic. -/
theorem cubic_count_of_minimal_counterexample {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (edge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (nbr : ∀ u, G.degree u = 3 → ∃ v, G.Adj u v ∧ G.degree v = 3)
    (noCycle : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ G)
    (smaller : ∀ (W : Type) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q) :
    2 * Fintype.card V + 3 ≤ 3 * (univ.filter (fun x => G.degree x = 3)).card := by
  classical
  let L := univ.filter fun x => G.degree x = 3
  let H := univ.filter fun x => 3 < G.degree x
  let L₂ := L.filter fun x => ((G.neighborFinset x).filter (fun x => 3 < G.degree x)).card = 2
  change 2 * Fintype.card V + 3 ≤ 3 * L.card
  have notThree (x : V) : G.degree x ≠ 3 ↔ 3 < G.degree x := by
    have h := hmin.trans (G.minDegree_le_degree x)
    omega
  have split : L.card + H.card = Fintype.card V := by
    simpa only [L, H, notThree, card_univ] using
      (univ : Finset V).card_filter_add_card_filter_not (fun x => G.degree x = 3)
  have hn : 0 < Fintype.card V := by
    by_contra! no
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    have zero : G.minDegree = 0 := by simp
    omega
  let : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨v⟩ := ‹Nonempty V›
  have positiveDegree : 0 < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]
    exact zero_lt_three.trans_le (hmin.trans (G.minDegree_le_degree v))
  obtain ⟨w, hw⟩ := card_pos.mp positiveDegree
  have cubic : ∃ u, G.degree u = 3 := by
    rcases edge ((G.mem_neighborFinset ..).mp hw) with h | h
    · exact ⟨v, h⟩
    · exact ⟨w, h⟩
  have htwo := highNeighbors_le_two G nbr
  have no4 : ¬ cycleGraph 4 ⊑ G := noCycle 2 (by decide)
  have sums : (∑ x ∈ H, G.degree x) = ∑ y ∈ L, ((G.neighborFinset y).filter (fun x => 3 < G.degree x)).card := by
    calc
      _ = ∑ x ∈ H, ∑ y ∈ L, if G.Adj x y then 1 else 0 := by
        apply sum_congr rfl
        intro x hx
        have hx' : G.degree x ≠ 3 := (notThree x).mpr (mem_filter.mp hx).2
        have eqN : L.filter (G.Adj x) = G.neighborFinset x := by
          ext y
          simp only [L, mem_filter, mem_univ, true_and, G.mem_neighborFinset]
          exact ⟨And.right, fun h => ⟨(edge h).resolve_left hx', h⟩⟩
        rw [Finset.sum_boole, eqN, G.card_neighborFinset_eq_degree, Nat.cast_id]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        have eqN : H.filter (fun x => G.Adj x y) = ((G.neighborFinset y).filter (fun x => 3 < G.degree x)) := by
          ext x
          simp [H, G.adj_comm, and_comm]
        rw [Finset.sum_boole, eqN, Nat.cast_id]
  have lower : 4 * H.card ≤ ∑ x ∈ H, G.degree x := by
    calc
      _ = ∑ _x ∈ H, 4 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum (fun x hx => (mem_filter.mp hx).2)
  have upper : ∑ y ∈ L, ((G.neighborFinset y).filter (fun x => 3 < G.degree x)).card ≤ L.card + L₂.card := by
    calc
      _ ≤ ∑ y ∈ L, (1 + if ((G.neighborFinset y).filter (fun x => 3 < G.degree x)).card = 2 then 1 else 0) := by
        apply sum_le_sum
        intro y hy
        have h := htwo y (mem_filter.mp hy).2
        split <;> omega
      _ = _ := by rw [sum_add_distrib, Finset.sum_boole]; simp [L₂]
  obtain ⟨Q, hQ⟩ := exists_high_graph G
  have cardQ : Fintype.card {x : V // 3 < G.degree x} = H.card :=
    Fintype.card_ofFinset (p := {x | 3 < G.degree x}) H (by simp [H])
  by_cases hlarge : 2 ≤ H.card
  · have hEdges : Q.edgeFinset.card ≤ 2 * H.card - 3 :=
      edge_bound_of_low_degree H.card _ Q cardQ hlarge
        (fun W _ K _ sub => high_subgraph_has_low_degree G cubic htwo noCycle smaller Q hQ K sub)
    have hL₂ : L₂.card ≤ Q.edgeFinset.card := two_high_count_le_edges G no4 Q hQ
    omega
  · have hL₂ : L₂.card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have a : ((G.neighborFinset x).filter (fun x => 3 < G.degree x)).card = 2 := (mem_filter.mp hx).2
      have b : ((G.neighborFinset x).filter (fun x => 3 < G.degree x)) ⊆ H := by
        intro w hw
        exact mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2⟩
      have := card_le_card b
      omega
    by_cases hnone : H.card = 0
    · have h := hmin.trans (G.minDegree_le_degree v)
      have hle := card_le_card (subset_univ (G.neighborFinset v))
      rw [card_univ, G.card_neighborFinset_eq_degree] at hle
      omega
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < H.card by omega)
      have h := six_le_card_of_high_vertex G hmin no4 x (mem_filter.mp hx).2
      omega

-- The finitary relabeling and critical-graph choice follow the merged R2 reduction.
private theorem same_minimum {W : Type*} (J : SimpleGraph W) (f g : Fintype W)
    (d e : DecidableRel J.Adj) :
    @SimpleGraph.minDegree W J f d = @SimpleGraph.minDegree W J g e := by
  cases Subsingleton.elim f g
  cases Subsingleton.elim d e
  rfl

private theorem classical_minimum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [d : DecidableRel G.Adj] (h : 3 ≤ G.minDegree) :
    (letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _; 3 ≤ G.minDegree) := by
  have hd : d = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  cases hd
  exact h

private theorem numbered {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : 3 ≤ G.minDegree)
    (bad : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) :
    ∃ H : SimpleGraph (Fin (Fintype.card V)), 3 ≤ H.minDegree ∧
      ¬ ∃ (k : ℕ) (v : Fin (Fintype.card V)) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k := by
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  let iso : H ≃g G := SimpleGraph.Iso.comap e G
  refine ⟨H,?_,?_⟩
  · exact classical_minimum H (minimum.trans iso.minDegree_eq.ge)
  · rintro ⟨k,v,c,hk,hc,hl⟩
    exact bad ⟨k,iso v,c.map iso.toHom,hk,hc.map iso.injective,by simpa using hl⟩

private theorem delete_high_edge {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n}
    (minimum : 3 ≤ G.minDegree) (adj : G.Adj a b)
    (ha : 4 ≤ G.degree a) (hb : 4 ≤ G.degree b) :
    3 ≤ (G.deleteEdges {s(a,b)}).minDegree := by
  let H := G.deleteEdges {s(a,b)}
  have : Nonempty (Fin n) := ⟨a⟩
  apply H.le_minDegree_of_forall_le_degree
  intro v
  have changeRow : H.neighborFinset v =
      if v = a then (G.neighborFinset v).erase b else
      if v = b then (G.neighborFinset v).erase a else G.neighborFinset v := by
    ext z
    split_ifs <;> simp only [H,mem_neighborFinset,deleteEdges_adj,Set.mem_singleton_iff,
      Sym2.eq_iff,mem_erase] <;> grind
  change 3 ≤ (H.neighborFinset v).card
  rw [changeRow]
  split_ifs with va vb
  · subst v
    rw [card_erase_of_mem ((G.mem_neighborFinset a b).mpr adj),card_neighborFinset_eq_degree]
    omega
  · subst v
    rw [card_erase_of_mem ((G.mem_neighborFinset b a).mpr adj.symm),card_neighborFinset_eq_degree]
    omega
  · exact minimum.trans (G.minDegree_le_degree v)

/-- A counterexample yields a graph on `Fin n` of no greater order, chosen by
minimizing order and then edge count. It has the usual local criticality
properties and at least two-thirds of its vertices plus one of degree three. -/
theorem exists_small_counterexample_with_cubic_bound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : 3 ≤ G.minDegree)
    (bad : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) :
    ∃ n ≤ Fintype.card V, ∃ H : SimpleGraph (Fin n), 3 ≤ H.minDegree ∧
      (¬ ∃ (k : ℕ) (v : Fin n) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) ∧
      (∀ S : Set (Fin n), S.Nonempty → S ≠ Set.univ → (H.induce S).minDegree < 3) ∧
      (∀ ⦃a b⦄, H.Adj a b → H.degree a = 3 ∨ H.degree b = 3) ∧
      (∀ a, ∃ b, H.Adj a b ∧ H.degree b = 3) ∧
      (∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
        Fintype.card W < n → 3 ≤ K.minDegree →
        ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ K) ∧
      2 * n + 3 ≤ 3 * (univ.filter (fun x => H.degree x = 3)).card := by
  let P {n : ℕ} (H : SimpleGraph (Fin n)) := 3 ≤ H.minDegree ∧
    ¬ ∃ (k : ℕ) (v : Fin n) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k
  have someOrder : ∃ n, ∃ H : SimpleGraph (Fin n), P H :=
    ⟨Fintype.card V,numbered G minimum bad⟩
  let n := Nat.find someOrder
  obtain ⟨J,hJ⟩ : ∃ J : SimpleGraph (Fin n), P J := Nat.find_spec someOrder
  have someSize : ∃ m, ∃ H : SimpleGraph (Fin n), P H ∧ H.edgeFinset.card = m :=
    ⟨_,J,hJ,rfl⟩
  obtain ⟨H,⟨hmin,noCycle⟩,edgeCount⟩ := Nat.find_spec someSize
  have proper (S : Set (Fin n)) (_ : S.Nonempty) (hne : S ≠ Set.univ) :
      (H.induce S).minDegree < 3 := by
    by_contra! h
    obtain ⟨v,hv⟩ := (Set.ne_univ_iff_exists_notMem S).mp hne
    have less : Fintype.card S < n := by
      simpa using Fintype.card_lt_of_injective_of_notMem (fun y : S => y.val) Subtype.val_injective
        (b := v) (fun ⟨y,eq⟩ => hv (eq ▸ y.property))
    have badS : ¬ ∃ (k : ℕ) (v : S) (c : (H.induce S).Walk v v),
        2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k := by
      rintro ⟨k,u,c,hk,hc,hl⟩
      let lift : H.induce S →g H := ⟨Subtype.val,fun hh => hh⟩
      exact noCycle ⟨k,u.val,c.map lift,hk,hc.map Subtype.val_injective,by simpa using hl⟩
    exact Nat.find_min someOrder less (numbered (H.induce S) h badS)
  have edge (a b : Fin n) (adj : H.Adj a b) : H.degree a = 3 ∨ H.degree b = 3 := by
    by_contra! h
    have ha := hmin.trans (H.minDegree_le_degree a)
    have hb := hmin.trans (H.minDegree_le_degree b)
    let K := H.deleteEdges {s(a,b)}
    have small : K.edgeFinset.card < Nat.find someSize := by
      have erased : K.edgeFinset = H.edgeFinset.erase s(a,b) := by
        ext e
        simp [K,edgeSet_deleteEdges,and_comm]
      rw [erased,← edgeCount]
      exact card_erase_lt_of_mem (H.mem_edgeFinset.mpr adj)
    have ma : 4 ≤ H.degree a := by omega
    have mb : 4 ≤ H.degree b := by omega
    have minK := classical_minimum K (delete_high_edge H hmin adj ma mb)
    apply Nat.find_min someSize small
    refine ⟨K,⟨minK,?_⟩,?_⟩
    · rintro ⟨k,v,c,hk,hc,hl⟩
      have leH : K ≤ H := H.deleteEdges_le _
      exact noCycle ⟨k,v,c.mapLe leH,hk,hc.mapLe leH,by simpa using hl⟩
    · apply congrArg Finset.card
      ext e
      simp only [SimpleGraph.mem_edgeFinset]
  have nbr (a : Fin n) : ∃ b, H.Adj a b ∧ H.degree b = 3 := by
    let S : Set (Fin n) := {v | v ≠ a}
    have lower := hmin.trans (H.minDegree_le_degree a)
    obtain ⟨b,hb⟩ := (H.degree_pos_iff_exists_adj a).mp (by omega)
    have sn : S.Nonempty := ⟨b,hb.ne.symm⟩
    have : Nonempty S := sn.to_subtype
    have small := proper S sn (by
      intro heq
      have ha : a ∈ S := heq ▸ Set.mem_univ a
      exact ha rfl)
    obtain ⟨v,hv⟩ := (H.induce S).exists_minimal_degree_vertex
    have smallDegree : (H.induce S).degree v < 3 :=
      lt_of_eq_of_lt (hv.symm.trans (same_minimum _ _ _ _ _)) small
    have changed : ((H.induce S).neighborFinset v).map (.subtype (· ∈ S)) =
        (H.neighborFinset v.val).erase a := by
      rw [SimpleGraph.map_neighborFinset_induce]
      ext z
      simp [S,and_comm]
    have count := congrArg Finset.card changed
    rw [card_map,card_neighborFinset_eq_degree] at count
    have general := hmin.trans (H.minDegree_le_degree v.val)
    by_cases ha : a ∈ H.neighborFinset v.val
    · rw [card_erase_of_mem ha,card_neighborFinset_eq_degree] at count
      exact ⟨v.val,((H.mem_neighborFinset v.val a).mp ha).symm,by omega⟩
    · rw [erase_eq_of_notMem ha,card_neighborFinset_eq_degree] at count
      omega

  have noCopy (k : ℕ) (hk : 2 ≤ k) : ¬ cycleGraph (2 ^ k) ⊑ H := by
    intro h
    have hpow : 3 ≤ 2 ^ k :=
      (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
    obtain ⟨v, c, hcycle, length⟩ := (cycleGraph_isContained_iff hpow).mp h
    exact noCycle ⟨k, v, c, hk, hcycle, length⟩
  have smaller (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj]
      (size : Fintype.card W < Fintype.card (Fin n)) (minimum : 3 ≤ K.minDegree) :
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ K := by
    have size' : Fintype.card W < n := by simpa using size
    by_contra! no
    have badK : ¬ ∃ (k : ℕ) (v : W) (c : K.Walk v v),
        2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
      rintro ⟨k, v, c, hk, hc, hl⟩
      have hpow : 3 ≤ 2 ^ k := hl ▸ hc.three_le_length
      exact (no k hk).false ((cycleGraph_isContained_iff hpow).mpr ⟨v, c, hc, hl⟩).some
    exact Nat.find_min someOrder size' (numbered K minimum badK)
  have count := cubic_count_of_minimal_counterexample H hmin (fun {a b} adj => edge a b adj)
    (fun a _ => nbr a) noCopy smaller
  refine ⟨n, Nat.find_min' someOrder (numbered G minimum bad), H, hmin, noCycle, proper,
    fun {a b} adj => edge a b adj, nbr, ?_, ?_⟩
  · intro W _ K _ size hK
    exact smaller W K (by simpa using size) hK
  · simpa using count

end Erdos64HighVertices
