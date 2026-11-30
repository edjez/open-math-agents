import Mathlib

/-! An edge weighting of a bridgeless subcubic graph with nonnegative total
weight has a nonnegative-weight simple cycle. -/
namespace Erdos64BridgelessWeights

open SimpleGraph Finset
open scoped Classical symmDiff
noncomputable section

variable {V : Type*} [Fintype V]

local instance (priority := high) graphAdjDecision (G : SimpleGraph V) :
    DecidableRel G.Adj := fun _ _ => Classical.propDecidable _

def edges (G : SimpleGraph V) : Finset (Sym2 V) := G.edgeFinset

def weight (w : Sym2 V → ℤ) (G : SimpleGraph V) : ℤ := ∑ e ∈ (edges G), w e

/-- Add the weights of the two incidences of an undirected edge. -/
def edgeWeight (half : V → V → ℤ) : Sym2 V → ℤ :=
  Sym2.lift ⟨fun u v => half u v + half v u, fun u v => add_comm (half u v) (half v u)⟩

/-- Summing the two incidence weights per edge is the same as summing over
all incidences grouped by their first endpoint. -/
theorem weight_eq_sum_neighbors (G : SimpleGraph V) (half : V → V → ℤ) :
    weight (edgeWeight half) G =
      ∑ v, ∑ u : G.neighborSet v, half v u.val := by
  classical
  have byEdge : (∑ d : G.Dart, half d.fst d.snd) = weight (edgeWeight half) G := by
    unfold weight
    calc
      (∑ d : G.Dart, half d.fst d.snd) =
          ∑ e ∈ edges G, ∑ d : G.Dart with d.edge = e, half d.fst d.snd :=
        (Finset.sum_fiberwise_of_maps_to (fun d _ => mem_edgeFinset.mpr d.edge_mem) _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        induction e using Sym2.ind with
        | h a b =>
          let d : G.Dart := ⟨(a,b),mem_edgeFinset.mp he⟩
          change (∑ t : G.Dart with t.edge = d.edge, half t.fst t.snd) = _
          rw [d.edge_fiber,Finset.sum_pair d.symm_ne.symm]
          rfl
  rw [← byEdge]
  calc
    (∑ d : G.Dart, half d.fst d.snd) =
        ∑ v, ∑ d : G.Dart with d.fst = v, half d.fst d.snd :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [G.dart_fst_fiber,Finset.sum_image (G.dartOfNeighborSet_injective v).injOn]
      rfl

private def edgeCount (G : SimpleGraph V) : ℕ := (edges G).card

@[simp] private theorem mem_edges {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ edges G ↔ e ∈ G.edgeSet := mem_edgeFinset

private theorem edges_subset {G H : SimpleGraph V} (h : G ≤ H) : edges G ⊆ edges H :=
  edgeFinset_subset_edgeFinset.mpr h

abbrev EvenGraphs (G : SimpleGraph V) :=
  {H : SimpleGraph V // H ≤ G ∧ ∀ v, Even (H.degree v)}

def evenCount (G : SimpleGraph V) : ℕ := Fintype.card (EvenGraphs G)

private theorem even_symmDiff {G H : SimpleGraph V}
    (evenG : ∀ v, Even (G.degree v)) (evenH : ∀ v, Even (H.degree v)) :
    ∀ v, Even ((G ∆ H).degree v) := by
  intro v
  let A := G.neighborFinset v
  let B := H.neighborFinset v
  have d : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun e eA eB =>
    (Finset.mem_sdiff.mp eA).2 (Finset.mem_sdiff.mp eB).1
  have h : (G ∆ H).degree v = (#A - #(A ∩ B)) + (#B - #(A ∩ B)) := by
    rw [← card_neighborFinset_eq_degree, symmDiff_def, neighborFinset_sup,
      neighborFinset_sdiff, neighborFinset_sdiff]
    change #((A \ B) ∪ (B \ A)) = _
    rw [Finset.card_union_of_disjoint d, Finset.card_sdiff, Finset.card_sdiff,
      Finset.inter_comm B A]
  have hA : #(A ∩ B) ≤ #A := card_le_card inter_subset_left
  have hB : #(A ∩ B) ≤ #B := card_le_card inter_subset_right
  obtain ⟨a,ha⟩ : Even #A := evenG v
  obtain ⟨b,hb⟩ : Even #B := evenH v
  exact ⟨a + b - #(A ∩ B), by omega⟩

private def toggle {G : SimpleGraph V} (C : EvenGraphs G) : EvenGraphs G ≃ EvenGraphs G where
  toFun H := ⟨H.val ∆ C.val,
    symmDiff_le_sup.trans (sup_le H.property.1 C.property.1),
    even_symmDiff H.property.2 C.property.2⟩
  invFun H := ⟨H.val ∆ C.val,
    symmDiff_le_sup.trans (sup_le H.property.1 C.property.1),
    even_symmDiff H.property.2 C.property.2⟩
  left_inv _ := Subtype.ext (symmDiff_symmDiff_cancel_right _ _)
  right_inv _ := Subtype.ext (symmDiff_symmDiff_cancel_right _ _)

private theorem toggle_mem {G : SimpleGraph V} {e : Sym2 V} (C H : EvenGraphs G)
    (he : e ∈ (edges C.val)) :
    e ∈ edges (toggle C H).val ↔ e ∉ (edges H.val) := by
  change e ∈ edges (H.val ∆ C.val) ↔ _
  simp only [mem_edges] at he ⊢
  simp [symmDiff_def,he]

private theorem edge_average {G : SimpleGraph V} (w : Sym2 V → ℤ)
    (e : Sym2 V) (C : EvenGraphs G) (he : e ∈ (edges C.val)) :
    (∑ J : EvenGraphs G, if e ∈ (edges J.val) then w e else 0) +
      (∑ J : EvenGraphs G, if e ∈ (edges J.val) then w e else 0) =
      (Fintype.card (EvenGraphs G) : ℤ) * w e := by
  let f (J : EvenGraphs G) := if e ∈ (edges J.val) then w e else (0 : ℤ)
  change (∑ J, f J) + (∑ J, f J) = _
  calc
    (∑ J, f J) + (∑ J, f J) = (∑ J, f J) + (∑ J, f (toggle C J)) := by
      rw [(toggle C).sum_comp f]
    _ = ∑ J, (f J + f (toggle C J)) := Finset.sum_add_distrib.symm
    _ = _ := by
      trans ∑ _ : EvenGraphs G, w e
      · apply Finset.sum_congr rfl
        intro J _
        change (if e ∈ (edges J.val) then w e else 0) +
          (if e ∈ edges (toggle C J).val then w e else 0) = w e
        simp only [toggle_mem C J he]
        split <;> simp_all
      · simp

private theorem degree_eq_ncard (G : SimpleGraph V) (v : V) :
    G.degree v = (G.neighborSet v).ncard := by
  rw [← card_neighborFinset_eq_degree, Set.ncard_eq_toFinset_card]
  congr 1
  ext x
  simp

private theorem degree_of_cycles {G : SimpleGraph V} (h : G.IsCycles) :
    ∀ v, Even (G.degree v) := by
  intro v
  rw [degree_eq_ncard]
  by_cases ne : (G.neighborSet v).Nonempty
  · rw [h ne]
    decide
  · rw [Set.not_nonempty_iff_eq_empty.mp ne, Set.ncard_empty]
    decide

private theorem cycles_of_degree {G H : SimpleGraph V} (hh : H ≤ G)
    (subcubic : ∀ v, G.degree v ≤ 3) (even : ∀ v, Even (H.degree v)) : H.IsCycles := by
  intro v hn
  have up := (degree_le_of_le hh : H.degree v ≤ G.degree v).trans (subcubic v)
  have ne : (H.neighborFinset v).Nonempty := by simpa [neighborFinset_def] using hn
  have pos : 0 < H.degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ne
  obtain ⟨k,hk⟩ := even v
  rw [← degree_eq_ncard]
  omega

private theorem covered_of_bridgeless {G : SimpleGraph V}
    (noBridge : ∀ e, e ∈ (edges G) → ¬ G.IsBridge e) :
    ∀ e, e ∈ (edges G) → ∃ J : EvenGraphs G, e ∈ (edges J.val) := by
  intro e he
  obtain ⟨v,p,hp,ep⟩ : ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ e ∈ p.edges := by
    by_contra! h
    exact noBridge e he ((isBridge_iff_forall_cycle_notMem (mem_edges.mp he)).2 h)
  refine ⟨⟨p.toSubgraph.spanningCoe,p.toSubgraph.spanningCoe_le,
    degree_of_cycles hp.isCycles_spanningCoe_toSubgraph⟩, ?_⟩
  rw [mem_edges, Subgraph.edgeSet_spanningCoe, p.mem_edges_toSubgraph]
  exact ep

private theorem sum_weight_as_indicators {G : SimpleGraph V} (w : Sym2 V → ℤ) :
    (∑ J : EvenGraphs G, weight w J.val) =
      ∑ e ∈ (edges G), ∑ J : EvenGraphs G, if e ∈ (edges J.val) then w e else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [← Finset.sum_filter]
  have eq : (edges G).filter (· ∈ (edges J.val)) = (edges J.val) := by
    ext e
    simp only [mem_filter]
    exact ⟨And.right, fun he => ⟨edges_subset J.property.1 he,he⟩⟩
  rw [weight,eq]

private theorem average {G : SimpleGraph V} (w : Sym2 V → ℤ)
    (noBridge : ∀ e, e ∈ (edges G) → ¬ G.IsBridge e) :
    (∑ J : EvenGraphs G, weight w J.val) + (∑ J : EvenGraphs G, weight w J.val) =
      (Fintype.card (EvenGraphs G) : ℤ) * weight w G := by
  rw [sum_weight_as_indicators, ← Finset.sum_add_distrib, weight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨C,hC⟩ := covered_of_bridgeless noBridge e he
  exact edge_average w e C hC

private theorem bounded_of_bounded_cycles {G : SimpleGraph V} (w : Sym2 V → ℤ) (limit : ℤ) (limit_nonpos : limit ≤ 0)
    (subcubic : ∀ v, G.degree v ≤ 3)
    (negative : ∀ H : SimpleGraph V, H ≤ G → ∀ (v : V) (p : H.Walk v v),
      p.IsCycle → weight w p.toSubgraph.spanningCoe ≤ limit) :
    ∀ H : SimpleGraph V, H ≤ G → (∀ v, Even (H.degree v)) →
      weight w H ≤ 0 ∧ ((edges H).Nonempty → weight w H ≤ limit) := by
  suffices h : ∀ n H, edgeCount H = n → H ≤ G →
      (∀ v, Even (H.degree v)) → weight w H ≤ 0 ∧ ((edges H).Nonempty → weight w H ≤ limit) from
    fun H hH even => h _ H rfl hH even
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H hn hH even
    by_cases ne : (edges H).Nonempty
    · obtain ⟨e,he⟩ := ne
      induction e using Sym2.ind with
      | h a b =>
        have adj : H.Adj a b := mem_edges.mp he
        have cyclic := cycles_of_degree hH subcubic even
        obtain ⟨v,p,hp,mem⟩ := adj_and_reachable_delete_edges_iff_exists_cycle.mp
          ⟨adj,cyclic.reachable_deleteEdges adj⟩
        let C := p.toSubgraph.spanningCoe
        have hCH : C ≤ H := p.toSubgraph.spanningCoe_le
        have hC : s(a,b) ∈ (edges C) := by
          change s(a,b) ∈ (edges p.toSubgraph.spanningCoe)
          rw [mem_edges, Subgraph.edgeSet_spanningCoe, p.mem_edges_toSubgraph]
          exact mem
        have hsubset : (edges C) ⊆ (edges H) := edges_subset hCH
        let R := H \ C
        have redges : (edges R) = (edges H) \ (edges C) := by
          ext x
          simp [R]
        have smaller : edgeCount R < n := by
          unfold edgeCount at hn ⊢
          rw [redges, Finset.card_sdiff_of_subset hsubset, hn]
          have hpos := card_pos.mpr ⟨_,hC⟩
          have hle := card_le_card hsubset
          omega
        have remEven : ∀ v, Even (R.degree v) := by
          change ∀ v, Even ((H \ C).degree v)
          have eq : H ∆ C = H \ C := by simp [symmDiff_def, sdiff_eq_bot_iff.mpr hCH]
          rw [← eq]
          exact even_symmDiff even (degree_of_cycles hp.isCycles_spanningCoe_toSubgraph)
        have rem := (ih (edgeCount R) smaller R rfl (sdiff_le.trans hH) remEven).1
        have neg := negative H hH v p hp
        change weight w C ≤ limit at neg
        have add : weight w R + weight w C = weight w H := by
          simpa only [weight,redges] using
            (Finset.sum_sdiff (f := w) hsubset)
        omega
    · have empty : (edges H) = ∅ := not_nonempty_iff_eq_empty.mp ne
      simp [weight,empty]

/-- A finite bridgeless subcubic graph with at least one edge and a nonnegative
total integer edge weight has a simple cycle of nonnegative weight. The walk is
returned in a spanning subgraph of the input. -/
theorem exists_nonnegative_cycle {G : SimpleGraph V} (w : Sym2 V → ℤ)
    (someEdge : (edges G).Nonempty) (subcubic : ∀ v, G.degree v ≤ 3)
    (noBridge : ∀ e, e ∈ (edges G) → ¬ G.IsBridge e)
    (nonnegative : 0 ≤ weight w G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∃ (v : V) (p : H.Walk v v),
      p.IsCycle ∧ 0 ≤ weight w p.toSubgraph.spanningCoe := by
  by_contra! negative
  have nonpos (J : EvenGraphs G) := bounded_of_bounded_cycles w (-1) (by decide) subcubic
    (fun H hH v p hp => by have := negative H hH v p hp; omega)
    J.val J.property.1 J.property.2
  obtain ⟨e,he⟩ := someEdge
  obtain ⟨J,hJ⟩ := covered_of_bridgeless noBridge e he
  have ne : (edges J.val).Nonempty := ⟨e,hJ⟩
  have sumNeg : (∑ J : EvenGraphs G, weight w J.val) < 0 := by
    calc
      (∑ J : EvenGraphs G, weight w J.val) < ∑ _ : EvenGraphs G, (0 : ℤ) :=
        Finset.sum_lt_sum (fun K _ => (nonpos K).1) ⟨J,mem_univ _,by have := (nonpos J).2 ne; omega⟩
      _ = 0 := by simp
  have avg := average w noBridge
  have mulNonNeg : 0 ≤ (Fintype.card (EvenGraphs G) : ℤ) * weight w G :=
    mul_nonneg (Int.natCast_nonneg _) nonnegative
  omega


/-- A sharp counting test for a cycle heavier than a prescribed nonpositive limit.
Every nonempty even subgraph is a union of one or more cycles. -/
theorem heavier_cycle_of_average {G : SimpleGraph V} (w : Sym2 V → ℤ) (limit : ℤ)
    (hle : limit ≤ 0) (subcubic : ∀ v, G.degree v ≤ 3)
    (noBridge : ∀ e, e ∈ edges G → ¬ G.IsBridge e)
    (dense : 2 * ((evenCount G : ℤ) - 1) * limit <
      (evenCount G : ℤ) * weight w G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∃ (v : V) (p : H.Walk v v),
      p.IsCycle ∧ limit < weight w p.toSubgraph.spanningCoe := by
  classical
  unfold evenCount at dense
  by_contra! negative
  let E : EvenGraphs G := ⟨⊥,bot_le,fun _ => by simp⟩
  have he : weight w E.val = 0 := by
    have empty : edges E.val = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have h := mem_edges.mp he
      change e ∈ (⊥ : SimpleGraph V).edgeSet at h
      simp at h
    simp only [weight,empty,Finset.sum_empty]
  have hn : 0 < Fintype.card (EvenGraphs G) := Fintype.card_pos_iff.mpr ⟨E⟩
  have bound : (∑ J : EvenGraphs G, weight w J.val) ≤
      ((Fintype.card (EvenGraphs G) : ℤ)-1)*limit := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ E),he,add_zero]
    calc
      _ ≤ ∑ _J ∈ Finset.univ.erase E, limit := by
        apply Finset.sum_le_sum
        intro J hJ
        apply (bounded_of_bounded_cycles w limit hle subcubic negative J.val J.property.1 J.property.2).2
        apply SimpleGraph.edgeFinset_nonempty.mpr
        intro h
        exact (Finset.mem_erase.mp hJ).1 (Subtype.ext (by exact h))
      _ = _ := by simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ Fintype.card (EvenGraphs G))]
  have hav := average w noBridge
  linarith

/-- Adding a nonbridge edge at least doubles the number of even edge subsets. -/
private theorem double_of_chord {G T : SimpleGraph V} (hT : T ≤ G) (conn : T.Connected)
    {a b : V} (ha : G.Adj a b) (ht : ¬ T.Adj a b) :
    let D := G.deleteEdges {s(a,b)}
    2 * Fintype.card (EvenGraphs D) ≤ Fintype.card (EvenGraphs G) := by
  classical
  let D := G.deleteEdges {s(a,b)}
  have hTD : T ≤ D := by
    intro x y hxy
    refine ⟨hT hxy,?_⟩
    intro eq
    have eq' : s(x,y) = s(a,b) := eq.1
    exact ht (show s(a,b) ∈ T.edgeSet from eq' ▸ (show s(x,y) ∈ T.edgeSet from hxy))
  have connD : D.Connected := conn.mono hTD
  obtain ⟨v,p,hp,he⟩ := adj_and_reachable_delete_edges_iff_exists_cycle.mp ⟨ha,connD a b⟩
  let C : EvenGraphs G := ⟨p.toSubgraph.spanningCoe,p.toSubgraph.spanningCoe_le,
    degree_of_cycles hp.isCycles_spanningCoe_toSubgraph⟩
  have hit : s(a,b) ∈ edges C.val := by
    change s(a,b) ∈ edges p.toSubgraph.spanningCoe
    rw [mem_edges,Subgraph.edgeSet_spanningCoe,p.mem_edges_toSubgraph]
    exact he
  let incl (J : EvenGraphs D) : EvenGraphs G :=
    ⟨J.val,J.property.1.trans (G.deleteEdges_le _),J.property.2⟩
  have inj : Function.Injective incl := fun _ _ h => Subtype.ext (congrArg (fun X : EvenGraphs G => X.val) h)
  have miss (J : EvenGraphs D) : s(a,b) ∉ edges (incl J).val := by
    intro hm
    have hd := edges_subset J.property.1 hm
    have h' : s(a,b) ∈ (G.deleteEdges {s(a,b)}).edgeSet := mem_edges.mp hd
    simp at h'
  let f : Bool × EvenGraphs D → EvenGraphs G := fun x =>
    if x.1 then toggle C (incl x.2) else incl x.2
  have injective : Function.Injective f := by
    rintro ⟨i,J⟩ ⟨j,K⟩ eq
    cases i <;> cases j <;> simp only [f,Bool.false_eq_true,if_false,if_true] at eq
    · exact Prod.ext rfl (inj eq)
    · exact False.elim (miss J (eq ▸ ((toggle_mem C (incl K) hit).mpr (miss K))))
    · exact False.elim (miss K (eq ▸ ((toggle_mem C (incl J) hit).mpr (miss J))))
    · exact Prod.ext rfl (inj ((toggle C).injective eq))
  simpa only [Fintype.card_prod,Fintype.card_bool] using Fintype.card_le_of_injective f injective

/-- A connected spanning subgraph leaves one independent binary choice for each
edge outside it. In particular a spanning tree yields the cycle rank bound. -/
theorem even_count_lower {T : SimpleGraph V} (conn : T.Connected) :
    ∀ G : SimpleGraph V, T ≤ G →
      2^((edges G).card-(edges T).card) ≤ Fintype.card (EvenGraphs G) := by
  classical
  suffices bound : ∀ n (G : SimpleGraph V), (edges G).card-(edges T).card=n → T ≤ G →
      2^n ≤ Fintype.card (EvenGraphs G) from fun G le => bound _ G rfl le
  intro n
  induction n with
  | zero =>
    intro G _ _
    exact Fintype.card_pos_iff.mpr ⟨⟨⊥,bot_le,fun _ => by simp⟩⟩
  | succ n ih =>
    intro G count ht
    have strict : ¬ edges G ⊆ edges T := fun h => by have := Finset.card_le_card h; omega
    obtain ⟨e,he,ne⟩ := Finset.not_subset.mp strict
    induction e using Sym2.ind with
    | h a b =>
      let D := G.deleteEdges {s(a,b)}
      have htd : T ≤ D := by
        intro x y hxy
        refine ⟨ht hxy,?_⟩
        intro eq
        have eq' : s(x,y) = s(a,b) := eq.1
        exact ne (mem_edges.mpr (eq' ▸ (show s(x,y) ∈ T.edgeSet from hxy)))
      have ed : edges D = (edges G).erase s(a,b) := by
        ext e
        change e ∈ edges (G.deleteEdges {s(a,b)}) ↔ _
        simp only [mem_edges,edgeSet_deleteEdges,Set.mem_sdiff,Set.mem_singleton_iff,Finset.mem_erase]
        tauto
      have dc : (edges D).card-(edges T).card=n := by
        rw [ed,Finset.card_erase_of_mem he]
        omega
      have small := ih D dc htd
      have twice := double_of_chord ht conn (mem_edges.mp he) (fun h => ne (mem_edges.mpr h))
      rw [pow_succ]; dsimp only at twice; change 2*Fintype.card (EvenGraphs D) ≤ _ at twice
      omega

/-- Every finite connected simple cubic graph has at least eight even edge subsets. -/
theorem eight_even_of_cubic {G : SimpleGraph V} (conn : G.Connected) (cubic : ∀ v, G.degree v=3) :
    8 ≤ evenCount G := by
  obtain ⟨T,ht,tree⟩ := conn.exists_isTree_le
  have count : (edges T).card+1=Fintype.card V := tree.card_edgeFinset
  have hand : Fintype.card V * 3 = 2*(edges G).card := by
    have sum := G.sum_degrees_eq_twice_card_edges
    rw [show G.edgeFinset = edges G by ext e; exact mem_edgeFinset.trans mem_edges.symm] at sum
    simpa only [cubic,Finset.sum_const,Finset.card_univ,smul_eq_mul] using sum
  obtain ⟨v⟩ := conn.nonempty
  have more := G.degree_lt_card_verts v
  rw [cubic] at more
  have exp : 3 ≤ (edges G).card-(edges T).card := by omega
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) exp).trans (even_count_lower tree.connected G ht)


end
end Erdos64BridgelessWeights
