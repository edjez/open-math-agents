import Erdos64PackedProjection
import Erdos64HighDensity
import Erdos64SparseProfile

/-! Excess-sensitive cubic density from packing disjoint triples and the
five finite cutoffs for projections of deficit at most six. -/
namespace Erdos64HighTriples
open SimpleGraph Finset
open scoped Classical

/-- The finite projection census reports these largest orders at each deficit. -/
def maxOrder : ℕ → ℕ
  | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 8 | 6 => 10 | _ => 0

/-- The number of cubic vertices without a high neighbor. -/
def zeroHighCubicCount {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  ((univ.filter (fun w => G.degree w = 3)).filter
    (fun w => ((G.neighborFinset w).filter (fun x => 3 < G.degree x)).card = 0)).card

/-- An upper bound M(d) on low-deficit projections yields a surplus bound
whenever all resulting host orders are too small. -/
theorem cubic_excess_of_packed_cutoff_with_zero_count {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (minimum : ∀ x, 3 ≤ G.degree x) (half : ℕ) (M : ℕ → ℕ)
    (order : 2*half+2 ≤ Fintype.card V)
    (reject : ∀ d, 2 ≤ d → d+zeroHighCubicCount G ≤ 2*half →
      5*M d+4*zeroHighCubicCount G < Fintype.card V+2*d)
    (edge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (nbr : ∀ x, G.degree x = 3 → ∃ y, G.Adj x y ∧ G.degree y = 3)
    (absent : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G)
    (smaller : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ K)
    (census : ∀ (W : Type) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      (∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ Q) →
      (∀ (Y : Type) [Fintype Y] (K : SimpleGraph Y) [DecidableRel K.Adj], K ⊑ Q → K.minDegree ≤ 2) →
      ∀ d, 2 ≤ d → d+zeroHighCubicCount G ≤ 2*half → Q.edgeFinset.card + d = 2*Fintype.card W → Fintype.card W ≤ M d) :
    2*Fintype.card {w : V // 3 < G.degree w} + (∑ w : {w : V // 3 < G.degree w}, (G.degree w.val-4)) + (2*half+2) ≤
      (univ.filter (fun w => G.degree w = 3)).card := by
  classical
  let H := univ.filter (fun w => 3 < G.degree w)
  let L := univ.filter (fun w => G.degree w = 3)
  let N (w : V) := (G.neighborFinset w).filter (fun x => 3 < G.degree x)
  let T (i : ℕ) := L.filter (fun w => (N w).card = i)
  let excess := ∑ w : {w : V // 3 < G.degree w}, (G.degree w.val-4)
  have hcard : Fintype.card {w : V // 3 < G.degree w} = H.card :=
    Fintype.card_ofFinset (p := {w | 3 < G.degree w}) H (by simp [H])
  change 2*_+excess+(2*half+2) ≤ L.card
  rw [hcard]
  have low {w : V} (hw : w ∈ L) : G.degree w = 3 := (mem_filter.mp hw).2
  have high {w : V} (hw : w ∈ H) : 3 < G.degree w := (mem_filter.mp hw).2
  have part (w : V) : ¬G.degree w = 3 ↔ 3 < G.degree w := by have := minimum w; omega
  have sides : L.card + H.card = Fintype.card V := by
    simpa only [L,H,part,card_univ] using (univ : Finset V).card_filter_add_card_filter_not (fun w => G.degree w = 3)
  have totalTwo := Erdos64HighVertices.highNeighbors_le_two G nbr
  have allClass : T 0 ∪ T 1 ∪ T 2 = L := by
    ext x
    have bound (hx : x ∈ L) : (N x).card ≤ 2 := totalTwo x (low hx)
    simp only [T,mem_union,mem_filter]
    constructor
    · rintro ((⟨h,_⟩|⟨h,_⟩)|⟨h,_⟩) <;> exact h
    · intro hx
      have hb := bound hx
      rcases (show (N x).card = 0 ∨ (N x).card = 1 ∨ (N x).card = 2 by omega) with q|q|q
      · exact Or.inl (Or.inl ⟨hx,q⟩)
      · exact Or.inl (Or.inr ⟨hx,q⟩)
      · exact Or.inr ⟨hx,q⟩
  have sep {i j : ℕ} (ne : i≠j) : Disjoint (T i) (T j) := Finset.disjoint_left.mpr
    (fun x hi hj => ne (((mem_filter.mp hi).2).symm.trans (mem_filter.mp hj).2))
  have dis01 := sep (by decide : 0≠1)
  have dis2 : Disjoint (T 0 ∪ T 1) (T 2) :=
    Finset.disjoint_union_left.mpr ⟨sep (by decide),sep (by decide)⟩
  have classCount := congrArg Finset.card allClass
  rw [card_union_of_disjoint dis2,card_union_of_disjoint dis01] at classCount
  have sumDegrees : ∑ w ∈ H, G.degree w = (T 1).card + 2*(T 2).card := by
    have first (v : V) (hv : v ∈ H) : L.filter (G.Adj v) = G.neighborFinset v := by
      ext w
      simp only [L,mem_filter,mem_univ,true_and,G.mem_neighborFinset]
      exact ⟨And.right,fun adj => ⟨(edge adj).resolve_left (by have := high hv; omega),adj⟩⟩
    have second (v : V) : H.filter (fun w => G.Adj w v) = N v := by
      ext w; simp [H,N,G.adj_comm,and_comm]
    have constant (i : ℕ) : ∑ w ∈ T i, (N w).card = i*(T i).card := by
      calc
        _ = ∑ _ ∈ T i, i := sum_congr rfl (fun _ hw => (mem_filter.mp hw).2)
        _ = _ := by simp [Nat.mul_comm]
    calc
      _ = ∑ v ∈ H, (L.filter (G.Adj v)).card := sum_congr rfl (fun v hv => by rw [first v hv,card_neighborFinset_eq_degree])
      _ = ∑ v ∈ L, (N v).card := by
        simpa only [bipartiteAbove,bipartiteBelow,second] using
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj (s := H) (t := L)
      _ = _ := by rw [← allClass,sum_union dis2,sum_union dis01,constant,constant,constant]; omega
  have highSum : 4*H.card+excess = ∑ w ∈ H, G.degree w := by
    have same : excess = ∑ w ∈ H, (G.degree w-4) := by
      apply sum_bij (fun x _ => x.val)
      · exact fun x _ => mem_filter.mpr ⟨mem_univ _,x.prop⟩
      · exact fun _ _ _ _ eq => Subtype.ext eq
      · exact fun v hv => ⟨⟨v,high hv⟩,mem_univ _,rfl⟩
      · exact fun _ _ => rfl
    rw [same]
    calc
      _ = ∑ w ∈ H, (4+(G.degree w-4)) := by simp [sum_add_distrib,Nat.mul_comm]
      _ = _ := sum_congr rfl (fun w hw => by have := high hw; omega)
  by_contra! fail
  obtain ⟨h₀,hh₀⟩ : H.Nonempty := by
    by_contra! emp
    have h0 : H.card = 0 := card_eq_zero.mpr emp
    have ez : ∑ w ∈ H, G.degree w = 0 := by simp [card_eq_zero.mp h0]
    omega
  have notlow {x : V} (hx : x ∈ H) {i : ℕ} (ht : x ∈ T i) : False := by
    have := high hx; have := low (mem_filter.mp ht).1; omega
  have cubicSome : L.Nonempty := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (G.neighborFinset h₀).card by rw [card_neighborFinset_eq_degree]; have := minimum h₀; omega)
    exact ⟨v,mem_filter.mpr ⟨mem_univ _, (edge ((G.mem_neighborFinset ..).mp hv)).resolve_left (by have := high hh₀; omega)⟩⟩
  let F := G.induce (T 1 : Set V)
  let neigh (w : V) := G.neighborFinset w ∩ T 1
  have induced (w : T 1) : F.degree w = (neigh w.val).card := by
    have eq := congrArg Finset.card (G.map_neighborFinset_induce (s := (T 1 : Set V)) w)
    rw [card_map,card_neighborFinset_eq_degree,Finset.toFinset_coe] at eq
    exact (congrArg (@SimpleGraph.degree _ F w) (Subsingleton.elim _ _)).trans eq
  have lowCount (w : V) : (G.neighborFinset w ∩ L).card + (N w).card = G.degree w := by
    have eq : G.neighborFinset w ∩ L = (G.neighborFinset w).filter (fun v => G.degree v=3) := by ext; simp [L]
    rw [eq,← card_neighborFinset_eq_degree]
    simpa only [N,part] using (G.neighborFinset w).card_filter_add_card_filter_not (fun v => G.degree v=3)
  have nearBound (w : V) : (neigh w).card ≤ (G.neighborFinset w ∩ L).card :=
    card_le_card (Finset.inter_subset_inter_left (filter_subset _ _))
  have upper (w : T 1) : F.degree w ≤ 2 := by
    rw [induced]; have := lowCount w.val; have := nearBound w.val
    have := low (mem_filter.mp w.prop).1; have := (mem_filter.mp w.prop).2; omega
  let C := (univ : Finset (T 1)).filter (fun w => F.degree w = 2)
  let B (v : V) := G.neighborFinset v ∩ T 1
  have covered : T 1 ⊆ C.map (Function.Embedding.subtype _) ∪ (T 0).biUnion B ∪ (T 2).biUnion B := by
    intro x hx
    let w : T 1 := ⟨x,hx⟩
    by_cases full : F.degree w=2
    · exact mem_union_left _ (mem_union_left _ (mem_map.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,full⟩,rfl⟩))
    have strict : (neigh x).card < (G.neighborFinset x ∩ L).card := by
      have lo := lowCount x; have eq := induced w; have up := upper w
      have deg := low (mem_filter.mp hx).1; have count := (mem_filter.mp hx).2
      change F.degree w = (neigh x).card at eq
      omega
    have existsY : ∃ y ∈ G.neighborFinset x ∩ L, y ∉ neigh x := by
      by_contra! sub
      exact (Nat.not_lt_of_ge (card_le_card sub)) strict
    obtain ⟨y,hy,outside⟩ := existsY
    have yz := mem_inter.mp hy
    have notOne : y ∉ T 1 := fun h => outside (mem_inter.mpr ⟨yz.1,h⟩)
    have byType : y ∈ T 0 ∨ y ∈ T 2 := by
      have inside : y ∈ T 0 ∪ T 1 ∪ T 2 := allClass.symm ▸ yz.2
      exact (mem_union.mp inside).imp (fun h => (mem_union.mp h).resolve_right notOne) id
    have inB : x ∈ B y := mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp yz.1).symm,hx⟩
    exact byType.elim (fun h => mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨y,h,inB⟩)))
      (fun h => mem_union_right _ (mem_biUnion.mpr ⟨y,h,inB⟩))
  have biBound (i : ℕ) : ((T i).biUnion B).card ≤ (3-i)*(T i).card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ T i, (3-i) := sum_le_sum (fun y hy => by
        have bound : (B y).card ≤ (G.neighborFinset y ∩ L).card := nearBound y
        have eq := lowCount y; have deg := low (mem_filter.mp hy).1; have count := (mem_filter.mp hy).2; omega)
      _ = _ := by simp [Nat.mul_comm]
  have oneBound : (T 1).card ≤ C.card+3*(T 0).card+(T 2).card := by
    have h := card_le_card covered
    have h' := card_union_le (C.map (Function.Embedding.subtype _) ∪ (T 0).biUnion B) ((T 2).biUnion B)
    have h'' := card_union_le (C.map (Function.Embedding.subtype _)) ((T 0).biUnion B)
    rw [card_map] at h''
    have zero := biBound 0; have two := biBound 2; omega
  let old (e : T 2) := (univ : Finset H).filter (fun v => G.Adj e.val v.val)
  have hsize (x : V) : ((univ : Finset H).filter (fun v => G.Adj x v.val)).card = (N x).card := by
    apply card_bij (fun v _ => v.val)
    · intro v hv
      exact mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr (mem_filter.mp hv).2,high v.prop⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro y hy
      obtain ⟨adj,hi⟩ := mem_filter.mp hy
      exact ⟨⟨y,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset ..).mp adj⟩,rfl⟩
  have chooseLabel (x : T 1) : ∃ y : H, G.Adj y.val x.val := by
    have cnt := (hsize x.val).trans (mem_filter.mp x.prop).2
    obtain ⟨y,hy⟩ := card_pos.mp (cnt.symm ▸ Nat.zero_lt_one)
    exact ⟨y,((mem_filter.mp hy).2).symm⟩
  choose label attached using chooseLabel
  obtain ⟨p,W,fw,Q,dq,packed,vertices,edges,no,degenerate⟩ := packed_projection G
    (Function.Embedding.subtype (fun x => x ∈ H)) (Function.Embedding.subtype (fun x => x ∈ T 2))
    (Function.Embedding.subtype (fun x => x ∈ T 1)) (fun a b eq => notlow a.prop ((show a.val=b.val from eq).symm ▸ b.prop))
    (fun a b eq => notlow a.prop ((show a.val=b.val from eq).symm ▸ b.prop))
    (fun a b eq => Finset.disjoint_left.mp (sep (by decide : 2≠1)) a.prop ((show a.val=b.val from eq).symm ▸ b.prop))
    (by rw [Fintype.card_coe]; have := card_pos.mpr cubicSome; omega) old
    (fun e => (hsize e.val).trans (mem_filter.mp e.prop).2) (fun _ _ h => (mem_filter.mp h).2.symm)
    label attached F (fun _ _ h => h) upper C (fun _ h => (mem_filter.mp h).2) absent smaller
  rw [Fintype.card_coe] at vertices edges
  have pos := card_pos.mpr (show H.Nonempty from ⟨h₀,hh₀⟩)
  have sparse : Q.edgeFinset.card + 2 ≤ 2*Fintype.card W := by
    by_cases enough : 2 ≤ Fintype.card W
    · have eq := Erdos64HighVertices.edge_bound_of_low_degree (Fintype.card W) W Q rfl enough degenerate
      omega
    · have eq : Fintype.card W = 1 := by omega
      have upper := Q.card_edgeFinset_le_card_choose_two
      rw [eq] at upper ⊢
      simpa using upper
  let d := 2*H.card-(T 2).card
  have de : d+(T 2).card = 2*H.card := by dsimp only [d]; omega
  have two : 2≤d := by omega
  obtain ⟨k,parity⟩ := Erdos64HighDensity.parity G minimum
  change L.card+excess = k+k at parity
  have budget : d+(T 0).card ≤ 2*half := by omega
  have zeroCount : zeroHighCubicCount G = (T 0).card := rfl
  have threshold : d+zeroHighCubicCount G ≤ 2*half := by rw [zeroCount]; exact budget
  have lim := census W Q no degenerate d two threshold (by omega)
  have numeric := order_bound (n := Fintype.card V) (h := H.card) (e := (T 2).card) (p := p)
    (d := d) (l₀ := (T 0).card) (l₁ := (T 1).card) (m := M d) (by omega) de (by omega) (by omega)
  exact (Nat.not_lt_of_ge numeric) (zeroCount ▸ reject d two threshold)

/-- An upper bound M(d) on low-deficit projections yields a surplus bound
whenever all resulting host orders are too small. -/
theorem cubic_excess_of_packed_cutoff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (minimum : ∀ x, 3 ≤ G.degree x) (half : ℕ) (M : ℕ → ℕ)
    (order : 2*half+2 ≤ Fintype.card V)
    (reject : ∀ d z, 2 ≤ d → d+z ≤ 2*half → 5*M d+4*z < Fintype.card V+2*d)
    (edge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (nbr : ∀ x, G.degree x = 3 → ∃ y, G.Adj x y ∧ G.degree y = 3)
    (absent : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G)
    (smaller : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ K)
    (census : ∀ (W : Type) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      (∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ Q) →
      (∀ (Y : Type) [Fintype Y] (K : SimpleGraph Y) [DecidableRel K.Adj], K ⊑ Q → K.minDegree ≤ 2) →
      ∀ d, 2 ≤ d → d ≤ 2*half → Q.edgeFinset.card + d = 2*Fintype.card W → Fintype.card W ≤ M d) :
    2*Fintype.card {w : V // 3 < G.degree w} + (∑ w : {w : V // 3 < G.degree w}, (G.degree w.val-4)) + (2*half+2) ≤
      (univ.filter (fun w => G.degree w = 3)).card := by
  apply cubic_excess_of_packed_cutoff_with_zero_count G minimum half M order
    (fun d two budget => reject d _ two budget) edge nbr absent smaller
  intro W _ Q _ no low d two budget count
  exact census W Q no low d two (by omega) count

/-- The finite hypothesis concerns only 2-degenerate dyadic-free projections
of edge deficit between two and six. The host order threshold is 38. -/
theorem cubic_excess_eight {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (minimum : ∀ x, 3 ≤ G.degree x) (order : 38 < Fintype.card V)
    (edge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (nbr : ∀ x, G.degree x = 3 → ∃ y, G.Adj x y ∧ G.degree y = 3)
    (absent : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G)
    (smaller : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ K)
    (census : ∀ (W : Type) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      (∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ Q) →
      (∀ (Y : Type) [Fintype Y] (K : SimpleGraph Y) [DecidableRel K.Adj], K ⊑ Q → K.minDegree ≤ 2) →
      ∀ d, 2 ≤ d → d ≤ 6 → Q.edgeFinset.card + d = 2*Fintype.card W → Fintype.card W ≤ maxOrder d) :
    2*Fintype.card {w : V // 3 < G.degree w} + (∑ w : {w : V // 3 < G.degree w}, (G.degree w.val-4)) + 8 ≤
      (univ.filter (fun w => G.degree w = 3)).card := by
  apply cubic_excess_of_packed_cutoff G minimum 3 maxOrder (by omega) _ edge nbr absent smaller census
  intro d z two budget
  by_contra! lim
  have h := small_deficit_order two budget lim (by
    refine ⟨?_,?_,?_,?_,?_⟩ <;> intro hd <;> rw [hd] <;> decide)
  omega

/-- The order-eight enumeration adds the two higher deficit cutoffs. -/
def maxOrderEight (d : ℕ) : ℕ := if d=7 then 13 else if d=8 then 15 else maxOrder d

/-- At order at least sixty the larger projection table gives ten extra cubic vertices. -/
theorem cubic_excess_ten_of_order_sixty {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (minimum : ∀ x, 3 ≤ G.degree x) (order : 59 < Fintype.card V)
    (edge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (nbr : ∀ x, G.degree x = 3 → ∃ y, G.Adj x y ∧ G.degree y = 3)
    (absent : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G)
    (smaller : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ K)
    (census : ∀ (W : Type) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      (∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ Q) →
      (∀ (Y : Type) [Fintype Y] (K : SimpleGraph Y) [DecidableRel K.Adj], K ⊑ Q → K.minDegree ≤ 2) →
      ∀ d, 2 ≤ d → d ≤ 8 → Q.edgeFinset.card + d = 2*Fintype.card W → Fintype.card W ≤ maxOrderEight d) :
    2*Fintype.card {w : V // 3 < G.degree w} + (∑ w : {w : V // 3 < G.degree w}, (G.degree w.val-4)) + 10 ≤
      (univ.filter (fun w => G.degree w = 3)).card := by
  apply cubic_excess_of_packed_cutoff G minimum 4 maxOrderEight (by omega) _ edge nbr absent smaller census
  intro d z two budget
  have eight : d ≤ 8 := by omega
  interval_cases d <;> simp [maxOrderEight,maxOrder] <;> omega

/-- The five kernel-checked finite cutoffs exclude all cubic deficits below eight,
including the excess of the high degrees. -/
theorem cubic_excess_eight_verified {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (minimum : ∀ x, 3 ≤ G.degree x) (order : 38 < Fintype.card V)
    (edge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (nbr : ∀ x, G.degree x = 3 → ∃ y, G.Adj x y ∧ G.degree y = 3)
    (absent : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G)
    (smaller : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ K) :
    2*Fintype.card {w : V // 3 < G.degree w} + (∑ w : {w : V // 3 < G.degree w}, (G.degree w.val-4)) + 8 ≤
      (univ.filter (fun w => G.degree w = 3)).card := by
  apply cubic_excess_eight G minimum order edge nbr absent smaller
  intro W _ Q _ no low d lo hi eqn
  exact Erdos64Sparse.order_of_small_deficit W Q no low d lo hi eqn

end Erdos64HighTriples
