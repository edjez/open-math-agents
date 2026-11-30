import Mathlib

/-! Simple terminal paths forced by cycle completion across a small cut. -/
namespace Erdos64TerminalSpectrum
open SimpleGraph

universe u
variable {V : Type u}

def PathLength (G : SimpleGraph V) (a b : V) (n : ℕ) : Prop :=
  ∃ p : G.Walk a b, p.IsPath ∧ p.length = n

/-- Two vertices on a simple cycle cut it into two simple paths. Their edge lists are disjoint even when the terminals are adjacent. -/
theorem split_cycle {J : SimpleGraph V} {a b v : V} (hab : a ≠ b)
    (c : J.Walk v v) (hc : c.IsCycle) (ha : a ∈ c.support) (hb : b ∈ c.support) :
    ∃ (p q : J.Walk a b), p.IsPath ∧ q.IsPath ∧
      p.edges.Disjoint q.edges ∧ p.length + q.length = c.length ∧
      ∀ e, e ∈ c.edges ↔ e ∈ p.edges ∨ e ∈ q.edges := by
  classical
  let d := c.rotate a ha
  have hd : d.IsCycle := hc.rotate ha
  have hb' : b ∈ d.support := (c.mem_support_rotate_iff a ha).mpr hb
  let p := d.takeUntil b hb'
  let r := d.dropUntil b hb'
  have hpr : p.append r = d := d.take_spec hb'
  have hcyc : (p.append r).IsCycle := hpr.symm ▸ hd
  refine ⟨p, r.reverse, hcyc.isPath_of_append_left (Walk.not_nil_of_ne hab.symm),
    (hcyc.isPath_of_append_right (Walk.not_nil_of_ne hab)).reverse, ?_, ?_, ?_⟩
  · have hn := hcyc.isTrail.edges_nodup
    rw [Walk.edges_append] at hn
    simpa using List.disjoint_of_nodup_append hn
  · have hl := congrArg Walk.length hpr
    simpa [d] using hl
  · intro e
    rw [← (c.rotate_edges a ha).mem_iff]
    change e ∈ d.edges ↔ _
    rw [← hpr]
    simp

private theorem terminal_edge_short {J : SimpleGraph V} {a b : V}
    (p : J.Walk a b) (hp : p.IsPath) (he : s(a,b) ∈ p.edges) : p.length = 1 := by
  cases p with
  | nil => simp at he
  | @cons a x b h q =>
    obtain ⟨hq,ha⟩ := (Walk.cons_isPath_iff h q).mp hp
    have hne : s(a,b) ∉ q.edges := fun hmem => ha (q.fst_mem_support_of_mem_edges hmem)
    have hax : s(a,b) = s(a,x) := by simpa [hne] using he
    have hxb : b = x := by simpa [h.ne] using hax
    subst b
    rw [(Walk.isPath_iff_nil.mp hq).eq_nil]
    rfl

/-- A cycle of prescribed length created by adding one edge is that edge
together with a simple terminal path in the original graph. -/
theorem path_of_added_edge {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    {m : ℕ} (hm : 3 ≤ m) (missing : ¬cycleGraph m ⊑ G)
    (found : cycleGraph m ⊑ (G ⊔ edge a b)) : PathLength G a b (m-1) := by
  classical
  let J := G ⊔ edge a b
  obtain ⟨v,c,hc,hl⟩ := (cycleGraph_isContained_iff hm).mp found
  have old {x y : V} (w : J.Walk x y) (h : s(a,b) ∉ w.edges) :
      ∀ e ∈ w.edges, e ∈ G.edgeSet := by
    intro e he
    have mem := w.edges_subset_edgeSet he
    rw [show J = G ⊔ edge a b from rfl, edgeSet_sup, edgeSet_edge_of_ne hab] at mem
    rcases mem with hG | hnew
    · exact hG
    · exact (h ((Set.mem_singleton_iff.mp hnew) ▸ he)).elim
  have he : s(a,b) ∈ c.edges := by
    by_contra hn
    exact missing ((cycleGraph_isContained_iff hm).mpr
      ⟨v,c.transfer G (old c hn),hc.transfer _,by simpa using hl⟩)
  obtain ⟨p,q,hp,hq,hdis,hadd,cover⟩ := split_cycle hab c hc
    (c.fst_mem_support_of_mem_edges he) (c.snd_mem_support_of_mem_edges he)
  rcases (cover _).mp he with h | h
  · have hone := terminal_edge_short p hp h
    have ho := old q (hdis h)
    exact ⟨q.transfer G ho,hq.transfer _,by simp; omega⟩
  · have hone := terminal_edge_short q hq h
    have ho := old p (hdis.symm h)
    exact ⟨p.transfer G ho,hp.transfer _,by simp; omega⟩

open Classical in
/-- Closing two nonadjacent marks in the same graph forces a path whose length
is one less than a power of two. Only the single-copy order is needed. -/
theorem mersenne_path [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab : a ≠ b) (fresh : ¬G.Adj a b)
    (da : 2 ≤ G.degree a) (db : 2 ≤ G.degree b)
    (others : ∀ x, x ≠ a → x ≠ b → 3 ≤ G.degree x)
    (absent : ∀ k ≥ 2, ¬cycleGraph (2^k) ⊑ G)
    (oracle : ∀ (J : SimpleGraph V) [DecidableRel J.Adj],
      (∀ x, 3 ≤ J.degree x) → ∃ k ≥ 2, cycleGraph (2^k) ⊑ J) :
    ∃ k ≥ 2, PathLength G a b (2^k-1) := by
  classical
  let J := G ⊔ edge a b
  have degree_mark (K : SimpleGraph V) [DecidableRel K.Adj] (u v : V) (huv : u ≠ v)
      (hn : ¬G.Adj u v) (eqn : K = G ⊔ edge u v) : K.degree u = G.degree u + 1 := by
    subst K
    have neighbors : (G ⊔ edge u v).neighborFinset u = insert v (G.neighborFinset u) := by
      ext x
      simp [mem_neighborFinset, edge_adj, huv, eq_comm, or_comm]
      grind
    rw [← card_neighborFinset_eq_degree, neighbors, Finset.card_insert_of_notMem]
    · rfl
    · simpa [mem_neighborFinset] using hn
  obtain ⟨k,hk,found⟩ := oracle J (by
    intro x
    by_cases hxa : x = a
    · subst x
      change 3 ≤ (G ⊔ edge a b).degree a
      rw [degree_mark _ a b hab fresh rfl]
      omega
    by_cases hxb : x = b
    · subst x
      change 3 ≤ (G ⊔ edge a b).degree b
      rw [degree_mark _ b a hab.symm (fun h => fresh h.symm) (by rw [edge_comm a b])]
      omega
    apply (others x hxa hxb).trans
    apply Finset.card_le_card
    intro y hy
    exact (mem_neighborFinset _ _ _).mpr (Or.inl ((mem_neighborFinset _ _ _).mp hy)))
  exact ⟨k,hk,path_of_added_edge hab (by have := Nat.pow_le_pow_right (by decide : 0 < 2) hk; omega)
    (absent k hk) found⟩

private abbrev Stays {J : SimpleGraph V} {x y : V} (w : J.Walk x y) (K : SimpleGraph V) :=
  ∀ e ∈ w.edges, e ∈ K.edgeSet

private abbrev SingleSide (G K : SimpleGraph V) (x : V) :=
  (∀ y, ¬G.Adj x y) ∨ (∀ y, ¬K.Adj x y)

/-- A walk cannot change summands unless an interior vertex is incident with
edges from both. The summands may share a terminal edge. -/
private theorem one_side (G K : SimpleGraph V) {x y : V} (p : (G ⊔ K).Walk x y)
    (interior : ∀ t ∈ p.support.tail.dropLast, SingleSide G K t) :
    Stays p G ∨ Stays p K := by
  induction p with
  | nil => exact Or.inl (by simp [Stays])
  | @cons u v z huv q ih =>
    cases q with
    | nil =>
      rcases huv with h | h
      · exact Or.inl (by simpa [Stays] using h)
      · exact Or.inr (by simpa [Stays] using h)
    | @cons v w z hvw r =>
      have hm : SingleSide G K v := interior v (by simp [List.dropLast_cons_of_ne_nil r.support_ne_nil])
      have htail : ∀ t ∈ (Walk.cons hvw r).support.tail.dropLast, SingleSide G K t := by
        intro t ht
        apply interior t
        simp only [Walk.support_cons, List.tail_cons, List.dropLast_cons_of_ne_nil r.support_ne_nil,
          List.mem_cons] at ht ⊢
        exact Or.inr ht
      rcases ih htail with hg | hk
      · have hv : G.Adj v w := hg s(v,w) (by simp)
        have hu : G.Adj u v := huv.elim id fun e => False.elim (hm.elim (fun no => no w hv)
          (fun no => no u e.symm))
        exact Or.inl (by simpa [Stays] using And.intro hu hg)
      · have hv : K.Adj v w := hk s(v,w) (by simp)
        have hu : K.Adj u v := huv.elim (fun e => False.elim (hm.elim (fun no => no u e.symm)
          (fun no => no w hv))) id
        exact Or.inr (by simpa [Stays] using And.intro hu hk)

private theorem path_interior {G : SimpleGraph V} {x y z : V} (p : G.Walk x y)
    (hp : p.IsPath) (hz : z ∈ p.support.tail.dropLast) : z ≠ x ∧ z ≠ y := by
  have nodup := hp.support_nodup
  have hx : x ∉ p.support.tail := by
    rw [← p.cons_tail_support] at nodup
    exact (List.nodup_cons.mp nodup).1
  have hy : y ∉ p.support.dropLast := by
    have eqn : p.support.dropLast ++ [y] = p.support := by
      simp
    rw [← eqn] at nodup
    exact fun h => List.disjoint_of_nodup_append nodup h (by simp)
  have hz' : z ∈ p.support.dropLast := by
    cases p with
    | nil => simp at hz
    | cons h q =>
      simp only [Walk.support_cons, List.tail_cons, List.dropLast_cons_of_ne_nil q.support_ne_nil,
        List.mem_cons] at hz ⊢
      exact Or.inr hz
  constructor
  · rintro rfl
    exact hx (List.dropLast_subset _ hz)
  · rintro rfl
    exact hy hz'

private theorem cycle_interior {G : SimpleGraph V} {x z : V} (p : G.Walk x x)
    (hp : p.IsCycle) (hz : z ∈ p.support.tail.dropLast) : z ≠ x := by
  have nodup := hp.support_nodup
  have eqn : p.support.tail.dropLast ++ [x] = p.support.tail := by
    have ne := List.ne_nil_of_mem (p.end_mem_tail_support hp.not_nil)
    have hl : p.support.tail.getLast ne = x := by
      cases p with
      | nil => simp at hp
      | cons h q => simp
    simpa [hl] using (List.dropLast_append_getLast ne)
  rw [← eqn] at nodup
  exact fun e => List.disjoint_of_nodup_append nodup hz (by simp [e])

/-- The cycle spectrum of a union along two terminals. Every cycle of a length
missing from both pieces is the sum of a simple terminal path from each piece. -/
theorem path_sum_of_two_terminal_union (G K : SimpleGraph V) {a b : V} (hab : a ≠ b)
    (overlap : ∀ x, x ≠ a → x ≠ b → (∀ y, ¬G.Adj x y) ∨ (∀ y, ¬K.Adj x y))
    {m : ℕ} (hm : 3 ≤ m) (oldG : ¬cycleGraph m ⊑ G) (oldK : ¬cycleGraph m ⊑ K)
    (found : cycleGraph m ⊑ (G ⊔ K)) :
    ∃ i j, PathLength G a b i ∧ PathLength K a b j ∧ i + j = m := by
  classical
  obtain ⟨v,c,hc,hlen⟩ := (cycleGraph_isContained_iff hm).mp found
  have crosses {x : V} (d : (G ⊔ K).Walk x x) (hd : d.IsCycle) (len : d.length = m) :
      ¬ (Stays d G ∨ Stays d K) := by
    rintro (h|h)
    · exact oldG ((cycleGraph_isContained_iff hm).mpr ⟨x,d.transfer G h,hd.transfer _,by simpa using len⟩)
    · exact oldK ((cycleGraph_isContained_iff hm).mpr ⟨x,d.transfer K h,hd.transfer _,by simpa using len⟩)
  have both (u w : V) (hpair : (u = a ∧ w = b) ∨ (u = b ∧ w = a)) : u ∈ c.support := by
    by_contra hu
    have sep : ∀ x, x ≠ u → x ≠ w → SingleSide G K x := by
      rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact overlap
      · exact fun x hb ha => overlap x ha hb
    by_cases hw : w ∈ c.support
    · let d := c.rotate w hw
      have hd : d.IsCycle := hc.rotate hw
      apply crosses d hd (by simpa [d] using hlen) (one_side G K d ?_)
      intro t ht
      have mem : t ∈ d.support := List.tail_subset _ (List.dropLast_subset _ ht)
      exact sep t (fun e => hu (e ▸ (c.mem_support_rotate_iff w hw).mp mem)) (cycle_interior d hd ht)
    · apply crosses c hc hlen (one_side G K c ?_)
      intro t ht
      have mem : t ∈ c.support := List.tail_subset _ (List.dropLast_subset _ ht)
      exact sep t (fun e => hu (e ▸ mem)) (fun e => hw (e ▸ mem))
  obtain ⟨p,q,hp,hq,_,hsum,hcover⟩ := split_cycle hab c hc
    (both a b (Or.inl ⟨rfl,rfl⟩)) (both b a (Or.inr ⟨rfl,rfl⟩))
  have mono (w : (G ⊔ K).Walk a b) (hw : w.IsPath) := one_side G K w
    (fun t ht => overlap t (path_interior w hw ht).1 (path_interior w hw ht).2)
  have combine (J : SimpleGraph V) (h₁ : Stays p J) (h₂ : Stays q J) : Stays c J :=
    fun e he => ((hcover e).mp he).elim (h₁ e) (h₂ e)
  rcases mono p hp with pg|pk <;> rcases mono q hq with qg|qk
  · exact (crosses c hc hlen (.inl (combine G pg qg))).elim
  · exact ⟨p.length,q.length,⟨p.transfer G pg,hp.transfer _,by simp⟩,⟨q.transfer K qk,hq.transfer _,by simp⟩,hsum.trans hlen⟩
  · exact ⟨q.length,p.length,⟨q.transfer G qg,hq.transfer _,by simp⟩,⟨p.transfer K pk,hp.transfer _,by simp⟩,by omega⟩
  · exact (crosses c hc hlen (.inr (combine K pk qk))).elim

private def retractHom {W : Type*} (G : SimpleGraph V) (f : V ↪ W) (r : W → V)
    (left : Function.LeftInverse r f) : G.map f →g G where
  toFun := r
  map_rel' := by
    rintro x y ⟨_,u,v,h,rfl,rfl⟩
    simpa [left u,left v] using h

private theorem no_new_cycle_in_image {W : Type*} (G : SimpleGraph V)
    (f : V ↪ W) (r : W → V) (left : Function.LeftInverse r f) {m : ℕ} (hm : 3 ≤ m)
    (missing : ¬cycleGraph m ⊑ G) : ¬cycleGraph m ⊑ G.map f := by
  rintro ⟨copy⟩
  obtain ⟨t,rfl⟩ : ∃ t, m = t + 3 := ⟨m-3,by omega⟩
  let back := retractHom G f r left
  have ran (i : Fin (t+3)) : f (r (copy i)) = copy i := by
    have hij : (cycleGraph (t+3)).Adj i (i+1) := by
      apply cycleGraph_adj.mpr
      simp
    obtain ⟨_,u,_,_,hu,_⟩ := copy.toHom.map_adj hij
    change f u = copy i at hu
    rw [← hu,left]
  apply missing
  refine ⟨(back.comp copy.toHom).toCopy ?_⟩
  intro x y e
  apply copy.injective
  exact (ran x).symm.trans ((congrArg f e).trans (ran y))

private theorem path_in_image {W : Type*} (G : SimpleGraph V)
    (f : V ↪ W) (r : W → V) (left : Function.LeftInverse r f)
    {a b : V} {n : ℕ} (h : PathLength (G.map f) (f a) (f b) n) : PathLength G a b n := by
  obtain ⟨p,hp,hlen⟩ := h
  have fixes {x y : W} (w : (G.map f).Walk x y) (hx : f (r x) = x) :
      ∀ z ∈ w.support, f (r z) = z := by
    induction w with
    | nil => simpa using hx
    | @cons x y _ adj q ih =>
      obtain ⟨_,u,v,_,eu,ev⟩ := adj
      have hy : f (r y) = y := by rw [← ev,left]
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact ih hy z hz
  let back := retractHom G f r left
  have hp' : (p.map back).IsPath := by
    rw [Walk.isPath_def,Walk.support_map]
    apply List.Nodup.map_on _ hp.support_nodup
    intro x hx y hy e
    have fixed := fixes p (by rw [left])
    exact (fixed x hx).symm.trans ((congrArg f e).trans (fixed y hy))
  have ra : back (f a) = a := left a
  have rb : back (f b) = b := left b
  exact ⟨(p.map back).copy ra rb,by simpa using hp',by simpa using hlen⟩

open Classical in
/-- Identify both pairs of terminals in two copies, allowing the terminal edge
to be present. The hypothesized counterexample threshold need only exceed
twice the auxiliary order minus two. -/
theorem double_identification [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab : a ≠ b) (da : 2 ≤ G.degree a) (db : 2 ≤ G.degree b)
    (others : ∀ x, x ≠ a → x ≠ b → 3 ≤ G.degree x)
    (absent : ∀ k ≥ 2, ¬cycleGraph (2^k) ⊑ G)
    (oracle : ∀ (W : Type u) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj],
      Fintype.card W = 2 * Fintype.card V - 2 → (∀ x, 3 ≤ J.degree x) →
      ∃ k ≥ 2, cycleGraph (2^k) ⊑ J) :
    ∃ k ≥ 2, ∃ i j, PathLength G a b i ∧ PathLength G a b j ∧ i + j = 2^k := by
  classical
  let T := {x : V // x ≠ a ∧ x ≠ b}
  let W := V ⊕ T
  let f : V ↪ W := ⟨Sum.inl,Sum.inl_injective⟩
  let right (x : V) : W := if h : x ≠ a ∧ x ≠ b then Sum.inr ⟨x,h⟩ else Sum.inl x
  let r : W → V := Sum.elim id Subtype.val
  have lf : Function.LeftInverse r f := fun _ => rfl
  have lr : Function.LeftInverse r right := by intro x; dsimp [right]; split <;> rfl
  let g : V ↪ W := ⟨right,lr.injective⟩
  have ga : g a = f a := by simp [g,right,f]
  have gb : g b = f b := by simp [g,right,f]
  have dis {x y : V} (h : f x = g y) : x = a ∨ x = b := by
    have eqn : x = y := by simpa [lf x,lr y,g] using congrArg r h
    subst y
    by_contra! hne
    simp [f,g,right,hne] at h
  let J := G.map f ⊔ G.map g
  have size : Fintype.card W = 2 * Fintype.card V - 2 := by
    have ht := Fintype.card_of_subtype (p := fun x : V => x ≠ a ∧ x ≠ b)
      ((Finset.univ.erase a).erase b) (by intro x; simp [and_comm])
    have nev : b ∈ (Finset.univ.erase a : Finset V) := by simp [hab.symm]
    have hbot : 2 ≤ Fintype.card V := by
      have subset : ({a,b} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      simpa [hab] using Finset.card_le_card subset
    rw [Finset.card_erase_of_mem nev,Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ] at ht
    change Fintype.card (V ⊕ T) = _
    rw [Fintype.card_sum]
    change Fintype.card {x : V // x ≠ a ∧ x ≠ b} = _ at ht
    have ht' : Fintype.card T = Fintype.card V - 1 - 1 := by
      convert ht using 1
    omega
  have nbr (e : V ↪ W) (le : G.map e ≤ J) (x : V) :
      (G.neighborFinset x).map e ⊆ J.neighborFinset (e x) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    exact (J.mem_neighborFinset ..).mpr (le (map_adj_apply.mpr ((G.mem_neighborFinset ..).mp hz)))
  have atMark (x y : V) (base : 2 ≤ G.degree x) (shared : g x = f x)
      (pair : ∀ z, z ≠ x → z ≠ y → z ≠ a ∧ z ≠ b) : 3 ≤ J.degree (f x) := by
    obtain ⟨z,hz,hzy⟩ := Finset.exists_mem_ne (show 1 < (G.neighborFinset x).card from base) y
    have hzx := ((G.mem_neighborFinset ..).mp hz).ne.symm
    have hz' := pair z hzx hzy
    have hbnew : g z ∉ (G.neighborFinset x).map f := by
      rintro mem
      obtain ⟨u,_,eqn⟩ := Finset.mem_map.mp mem
      have uz : u = z := by simpa [g,lf u,lr z] using congrArg r eqn
      subst u
      exact (dis eqn).elim hz'.1 hz'.2
    have inside : insert (g z) ((G.neighborFinset x).map f) ⊆ J.neighborFinset (f x) := by
      apply Finset.insert_subset
      · rw [← shared]
        exact nbr g le_sup_right x (Finset.mem_map.mpr ⟨z,hz,rfl⟩)
      · exact nbr f le_sup_left x
    have count := Finset.card_le_card inside
    rw [Finset.card_insert_of_notMem hbnew,Finset.card_map] at count
    exact (Nat.succ_le_succ base).trans count
  have degrees (w : W) : 3 ≤ J.degree w := by
    cases w with
    | inl x =>
      by_cases ha : x = a
      · subst x; exact atMark a b da ga (fun _ ha hb => ⟨ha,hb⟩)
      by_cases hb : x = b
      · subst x; exact atMark b a db gb (fun _ hb ha => ⟨ha,hb⟩)
      have hn := Finset.card_le_card (nbr f le_sup_left x)
      rw [Finset.card_map] at hn
      exact (others x ha hb).trans hn
    | inr z =>
      obtain ⟨x,hx⟩ := z
      have hn := Finset.card_le_card (nbr g le_sup_right x)
      rw [Finset.card_map] at hn
      have he : g x = Sum.inr ⟨x,hx⟩ := by simp [g,right,hx]
      rw [← he]
      exact (others x hx.1 hx.2).trans hn
  obtain ⟨k,hk,cyc⟩ := oracle W J size degrees
  have hm : 3 ≤ 2^k := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hk; omega
  have ov (w : W) (h₁ : w ≠ f a) (h₂ : w ≠ f b) :
      SingleSide (G.map f) (G.map g) w := by
    by_cases hf : ∃ x, f x = w
    · right
      obtain ⟨x,rfl⟩ := hf
      rintro y ⟨_,u,_,_,hu,_⟩
      exact (dis hu.symm).elim (fun ha => h₁ (congrArg f ha)) (fun hb => h₂ (congrArg f hb))
    · left
      rintro y ⟨_,u,_,_,hu,_⟩
      exact hf ⟨u,hu⟩
  obtain ⟨i,j,pi,pj,sum⟩ := path_sum_of_two_terminal_union _ _ (f.injective.ne hab) ov hm
    (no_new_cycle_in_image G f r lf hm (absent k hk))
    (no_new_cycle_in_image G g r lr hm (absent k hk)) cyc
  rw [← ga,← gb] at pj
  exact ⟨k,hk,i,j,path_in_image G f r lf pi,path_in_image G g r lr pj,sum⟩

private theorem pendant_cycle {W : Type*} (J : SimpleGraph W) (u v : W)
    (isol : u = v ∨ ∀ z, ¬J.Adj u z) {m : ℕ} (hm : 3 ≤ m) (bad : ¬cycleGraph m ⊑ J) :
    ¬cycleGraph m ⊑ (J ⊔ edge u v) := by
  by_cases h : u = v
  · subst v; simpa using bad
  intro hcyc
  obtain ⟨p,_,_⟩ := path_of_added_edge h hm bad hcyc
  cases p with
  | nil => exact h rfl
  | cons adj _ => exact (isol.resolve_left h) _ adj

private theorem pendant_path {W : Type*} [DecidableEq W] (J : SimpleGraph W) (u v y : W)
    (isol : u = v ∨ ∀ z, ¬J.Adj u z) (uy : u ≠ y) {n : ℕ}
    (path : PathLength (J ⊔ edge u v) u y n) :
    ∃ j, PathLength J v y j ∧ j + (if u = v then 0 else 1) = n := by
  by_cases h : u = v
  · subst v; exact ⟨n,by simpa using path,by simp⟩
  have no := isol.resolve_left h
  obtain ⟨p,hp,hlen⟩ := path
  cases p with
  | nil => exact (uy rfl).elim
  | @cons _ x _ first q =>
    have hvx : v = x := by
      rcases first with e|e
      · exact (no x e).elim
      · have ex := (edge_adj ..).mp e
        grind
    subst x
    obtain ⟨hq,hu⟩ := (Walk.cons_isPath_iff ..).mp hp
    have old : ∀ e ∈ q.edges, e ∈ J.edgeSet := by
      intro e he
      have mem := q.edges_subset_edgeSet he
      rw [edgeSet_sup,edgeSet_edge_of_ne h] at mem
      rcases mem with hg|hs
      · exact hg
      · have eqn := Set.mem_singleton_iff.mp hs
        exact (hu (q.fst_mem_support_of_mem_edges (eqn ▸ he))).elim
    exact ⟨q.length,⟨q.transfer J old,hq.transfer _,by simp⟩,by simpa [h] using hlen⟩

private theorem path_symm {W : Type*} {J : SimpleGraph W} {x y : W} {n : ℕ}
    (p : PathLength J x y n) : PathLength J y x n := by
  obtain ⟨q,hq,hl⟩ := p
  exact ⟨q.reverse,hq.reverse,by simpa using hl⟩

open Classical in
/-- Join the two copies at the second mark by an edge. The first mark is either
identified or connected by another edge. A dyadic cycle then forces a shifted
sum of two simple terminal paths. Both order bounds are exact. -/
theorem double_with_links [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab : a ≠ b) (da : 2 ≤ G.degree a) (db : 2 ≤ G.degree b)
    (others : ∀ x, x ≠ a → x ≠ b → 3 ≤ G.degree x)
    (absent : ∀ k ≥ 2, ¬cycleGraph (2^k) ⊑ G) (joinA : Bool)
    (oracle : ∀ (W : Type u) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj],
      Fintype.card W = 2 * Fintype.card V - (if joinA then 0 else 1) →
      (∀ x, 3 ≤ J.degree x) → ∃ k ≥ 2, cycleGraph (2^k) ⊑ J) :
    ∃ k ≥ 2, ∃ i j, PathLength G a b i ∧ PathLength G a b j ∧
      i + j + (if joinA then 2 else 1) = 2^k := by
  classical
  let keep (x : V) := x ≠ a ∨ joinA = true
  let T := {x : V // keep x}
  let W := V ⊕ T
  let f : V ↪ W := ⟨Sum.inl,Sum.inl_injective⟩
  let right (x : V) : W := if h : keep x then Sum.inr ⟨x,h⟩ else Sum.inl x
  let r : W → V := Sum.elim id Subtype.val
  have lf : Function.LeftInverse r f := fun _ => rfl
  have lr : Function.LeftInverse r right := by intro x; dsimp [right]; split <;> rfl
  let g : V ↪ W := ⟨right,lr.injective⟩
  have same {x y : V} (h : f x = g y) : x = y := by
    simpa [lf x,lr y,g] using congrArg r h
  have apart {z : V} (hz : keep z) : f z ≠ g z := by simp [f,g,right,hz]
  have coincide {x y : V} (h : f x = g y) : x = a := by
    obtain rfl := same h
    by_contra hx
    exact apart (Or.inl hx) h
  have hb : f b ≠ g b := apart (Or.inl hab.symm)
  have dist : f b ≠ g a := fun eqn => hab (same eqn).symm
  let R := (G.map g) ⊔ edge (f a) (g a)
  let K := R ⊔ edge (f b) (g b)
  let J := G.map f ⊔ K
  let : DecidableRel J.Adj := Classical.decRel _
  have leftLe : G.map f ≤ J := le_sup_left
  have rightLe : G.map g ≤ J :=
    (show G.map g ≤ R from le_sup_left).trans ((show R ≤ K from le_sup_left).trans le_sup_right)
  have linkA (h : f a ≠ g a) : J.Adj (f a) (g a) :=
    Or.inr (Or.inl (Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,h⟩)))
  have linkB : J.Adj (f b) (g b) :=
    Or.inr (Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hb⟩))
  have size : Fintype.card W = 2 * Fintype.card V - (if joinA then 0 else 1) := by
    have cardT : Fintype.card T = Fintype.card V - (if joinA then 0 else 1) := by
      change Fintype.card {x // keep x} = _
      by_cases hj : joinA = true
      · rw [Fintype.card_of_subtype (p := keep) Finset.univ (by intro x; simp [keep,hj])]
        simp [hj]
      · rw [Fintype.card_of_subtype (p := keep) (Finset.univ.erase a)
          (by intro x; simp [keep,hj]),Finset.card_erase_of_mem (Finset.mem_univ a)]
        simp [hj]
    have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
    change Fintype.card (V ⊕ T) = _
    rw [Fintype.card_sum,cardT]
    cases joinA <;> simp <;> omega
  have nbr (e : V ↪ W) (le : G.map e ≤ J) (x : V) :
      (G.neighborFinset x).map e ⊆ J.neighborFinset (e x) := by
    rintro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    exact (J.mem_neighborFinset ..).mpr (le (map_adj_apply.mpr ((G.mem_neighborFinset ..).mp hz)))
  have marked (e e' : V ↪ W) (le : G.map e ≤ J) (le' : G.map e' ≤ J)
      (same_ : ∀ {x y}, e x = e' y → x = y) (apart_ : ∀ {x}, x ≠ a → e x ≠ e' x)
      (x : V) (base : 2 ≤ G.degree x) (link : e x ≠ e' x → J.Adj (e x) (e' x)) :
      3 ≤ J.degree (e x) := by
    obtain ⟨v,adj,new⟩ : ∃ v, J.Adj (e x) v ∧ v ∉ (G.neighborFinset x).map e := by
      by_cases h : e x = e' x
      · obtain ⟨z,hz,hza⟩ := Finset.exists_mem_ne (show 1 < (G.neighborFinset x).card from base) a
        refine ⟨e' z,?_,?_⟩
        · rw [h]
          exact (J.mem_neighborFinset ..).mp (nbr e' le' x (Finset.mem_map.mpr ⟨z,hz,rfl⟩))
        · rintro mem
          obtain ⟨u,_,eqn⟩ := Finset.mem_map.mp mem
          obtain rfl := same_ eqn
          exact apart_ hza eqn
      · refine ⟨e' x,link h,?_⟩
        rintro mem
        obtain ⟨u,hu,eqn⟩ := Finset.mem_map.mp mem
        obtain rfl := same_ eqn
        exact ((G.mem_neighborFinset ..).mp hu).ne rfl
    have inside : insert v ((G.neighborFinset x).map e) ⊆ J.neighborFinset (e x) :=
      Finset.insert_subset ((J.mem_neighborFinset ..).mpr adj) (nbr e le x)
    have count := Finset.card_le_card inside
    rw [Finset.card_insert_of_notMem new,Finset.card_map] at count
    exact (Nat.succ_le_succ base).trans count
  have floor (e e' : V ↪ W) (le : G.map e ≤ J) (le' : G.map e' ≤ J)
      (same_ : ∀ {x y}, e x = e' y → x = y) (apart_ : ∀ {x}, x ≠ a → e x ≠ e' x)
      (aLink : e a ≠ e' a → J.Adj (e a) (e' a)) (bLink : J.Adj (e b) (e' b))
      (x : V) : 3 ≤ J.degree (e x) := by
    by_cases ha : x = a
    · subst x; exact marked e e' le le' same_ apart_ a da aLink
    by_cases hb' : x = b
    · subst x; exact marked e e' le le' same_ apart_ b db (fun _ => bLink)
    have hn := Finset.card_le_card (nbr e le x)
    rw [Finset.card_map] at hn
    exact (others x ha hb').trans hn
  have min3 (w : W) : 3 ≤ J.degree w := by
    cases w with
    | inl x =>
      exact floor f g leftLe rightLe same (fun hx => apart (Or.inl hx)) linkA linkB x
    | inr z =>
      obtain ⟨x,hx⟩ := z
      have he : g x = Sum.inr ⟨x,hx⟩ := by simp [g,right,hx]
      rw [← he]
      exact floor g f rightLe leftLe (fun h => (same h.symm).symm)
        (fun hx h => apart (Or.inl hx) h.symm) (fun h => (linkA h.symm).symm) linkB.symm x
  obtain ⟨k,hk,cyc⟩ := oracle W J size min3
  have hm : 3 ≤ 2^k := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hk; omega
  have noA : f a = g a ∨ ∀ z, ¬(G.map g).Adj (f a) z := by
    by_cases h : f a = g a
    · exact .inl h
    · right
      rintro z ⟨_,u,_,_,hu,_⟩
      obtain rfl := same hu.symm
      exact h hu.symm
  have noB : ∀ z, ¬R.Adj (f b) z := by
    rintro z (e|e)
    · obtain ⟨_,u,_,_,hu,_⟩ := e
      exact hab (coincide hu.symm).symm
    · rcases ((edge_adj ..).mp e).1 with e | e
      · exact hab (f.injective e.1).symm
      · exact dist e.1
  have ov (w : W) (ha' : w ≠ f a) (hb' : w ≠ f b) : SingleSide (G.map f) K w := by
    by_cases hf : ∃ x, f x = w
    · obtain ⟨x,rfl⟩ := hf
      have leftAway {z : V} (eqn : f x = g z) : False := ha' (congrArg f (coincide eqn))
      right
      rintro y ((e|e)|e)
      · obtain ⟨_,u,_,_,hu,_⟩ := e
        exact leftAway hu.symm
      · exact ((edge_adj ..).mp e).1.elim (fun e => ha' e.1) (fun e => leftAway e.1)
      · exact ((edge_adj ..).mp e).1.elim (fun e => hb' e.1) (fun e => leftAway e.1)
    · left
      rintro y ⟨_,u,_,_,hu,_⟩
      exact hf ⟨u,hu⟩
  have oldR := pendant_cycle _ (f a) (g a) noA hm (no_new_cycle_in_image G g r lr hm (absent k hk))
  have oldK := pendant_cycle R (f b) (g b) (.inr noB) hm oldR
  obtain ⟨i,n,pi,pn,sum⟩ := path_sum_of_two_terminal_union _ _ (f.injective.ne hab) ov hm
    (no_new_cycle_in_image G f r lf hm (absent k hk)) oldK cyc
  obtain ⟨l,pl,hlen⟩ := pendant_path R (f b) (g b) (f a) (.inr noB) (f.injective.ne hab.symm)
    (path_symm pn)
  obtain ⟨j,pj,hj⟩ := pendant_path (G.map g) (f a) (g a) (g b) noA
    (fun h => hab (same h)) (path_symm pl)
  refine ⟨k,hk,i,j,path_in_image G f r lf pi,path_in_image G g r lr pj,?_⟩
  rw [if_neg hb] at hlen
  by_cases choice : joinA = true
  · have h := apart (z := a) (Or.inr choice)
    simp [h] at hj
    simp [choice]
    omega
  · have h : f a = g a := by simp [f,g,right,keep,choice]
    simp [h] at hj
    simp [choice]
    omega

open Classical in
/-- All three two-copy obstructions for a minimum-order counterexample, stated
simultaneously. Each shift is allowed its own pair of paths and exponent. -/
theorem three_shifts [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab : a ≠ b) (da : 2 ≤ G.degree a) (db : 2 ≤ G.degree b)
    (others : ∀ x, x ≠ a → x ≠ b → 3 ≤ G.degree x)
    (absent : ∀ k ≥ 2, ¬cycleGraph (2^k) ⊑ G) {N : ℕ} (small : 2 * Fintype.card V < N)
    (smaller : ∀ (W : Type u) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj],
      Fintype.card W < N → (∀ x, 3 ≤ J.degree x) → ∃ k ≥ 2, cycleGraph (2^k) ⊑ J) :
    ∀ s ≤ 2, ∃ k ≥ 2, ∃ i j, PathLength G a b i ∧ PathLength G a b j ∧ i+j+s = 2^k := by
  intro s hs
  interval_cases s
  · simpa using double_identification G hab da db others absent
      (fun W _ J _ hc => smaller W J (by omega))
  · simpa using double_with_links G hab da db others absent false
      (fun W _ J _ hc => smaller W J (by simp at hc; omega))
  · simpa using double_with_links G hab da db others absent true
      (fun W _ J _ hc => smaller W J (by simp at hc; omega))

open Classical in
/-- A smaller mixed assembly rules out uniform parity of the simple terminal
paths, even if the auxiliary graph itself is nonbipartite. -/
theorem both_parities [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab : a ≠ b) (da : 2 ≤ G.degree a) (db : 2 ≤ G.degree b)
    (others : ∀ x, x ≠ a → x ≠ b → 3 ≤ G.degree x)
    (absent : ∀ k ≥ 2, ¬cycleGraph (2^k) ⊑ G) {N : ℕ} (small : 2 * Fintype.card V-1 < N)
    (smaller : ∀ (W : Type u) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj],
      Fintype.card W < N → (∀ x, 3 ≤ J.degree x) → ∃ k ≥ 2, cycleGraph (2^k) ⊑ J) :
    ∃ i j, PathLength G a b i ∧ PathLength G a b j ∧ i % 2 = 0 ∧ j % 2 = 1 := by
  obtain ⟨k,hk,i,j,hi,hj,h⟩ := double_with_links G hab da db others absent false
    (fun W _ J _ hc => smaller W J (by simp at hc; omega))
  simp at h
  have powEven : 2 ^ k % 2 = 0 := by
    cases k with
    | zero => omega
    | succ k => simp [pow_succ]
  by_cases e : i % 2 = 0
  · exact ⟨i,j,hi,hj,e,by omega⟩
  · exact ⟨j,i,hj,hi,by omega,by omega⟩

end Erdos64TerminalSpectrum
