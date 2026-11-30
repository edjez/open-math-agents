import Mathlib

/-! A one-defect cycle theorem characterizes every nonedge at a second mark. -/
namespace Erdos64MarkedSaturation
open SimpleGraph
universe u
variable {V : Type u}

/-- Two vertices on a simple cycle cut it into two simple paths. Their edge lists are disjoint even when the terminals are adjacent. -/
private theorem split_cycle {J : SimpleGraph V} {a b v : V} (hab : a ≠ b)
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
private theorem path_of_added_edge {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    {m : ℕ} (hm : 3 ≤ m) (missing : ¬cycleGraph m ⊑ G)
    (found : cycleGraph m ⊑ (G ⊔ edge a b)) : (∃ p : G.Walk a b, p.IsPath ∧ p.length = m-1) := by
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
/-- If all one-defect repairs contain a cycle of an allowed length, the
nonneighbors of either mark are exactly the endpoints of simple paths one
shorter than an allowed cycle. The hypothesis may use any set of lengths. -/
theorem marked_neighborhood [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (allowed : ℕ → Prop) (one : ∀ (J : SimpleGraph V) [DecidableRel J.Adj] (z : V),
      2 ≤ J.degree z → (∀ y ≠ z, 3 ≤ J.degree y) →
      ∃ m ≥ 3, allowed m ∧ cycleGraph m ⊑ J)
    (absent : ∀ m, allowed m → ¬cycleGraph m ⊑ G)
    (r s : V) (dr : 2 ≤ G.degree r) (ds : 2 ≤ G.degree s)
    (regular : ∀ y, y ≠ r → y ≠ s → 3 ≤ G.degree y) (x : V) (rx : r ≠ x) :
    ¬G.Adj r x ↔ ∃ p : G.Walk r x, p.IsPath ∧ 3 ≤ p.length+1 ∧ allowed (p.length+1) := by
  classical
  constructor
  · intro nonedge
    let J := G ⊔ edge r x
    have grow : J.neighborFinset r = insert x (G.neighborFinset r) := by
      ext y
      simp [J,mem_neighborFinset,edge_adj,rx,eq_comm,or_comm]
      grind
    have inherit (y : V) : G.degree y ≤ J.degree y := by
      apply Finset.card_le_card
      intro z hz
      exact (J.mem_neighborFinset ..).mpr (Or.inl ((G.mem_neighborFinset ..).mp hz))
    have newDeg : 3 ≤ J.degree r := by
      rw [← card_neighborFinset_eq_degree,grow,Finset.card_insert_of_notMem]
      · exact Nat.succ_le_succ dr
      · simpa [mem_neighborFinset] using nonedge
    obtain ⟨m,hm,good,cyc⟩ := one J s (ds.trans (inherit s)) (by
      intro y ys
      by_cases yr : y = r
      · subst y; exact newDeg
      · exact (regular y yr ys).trans (inherit y))
    obtain ⟨p,hp,len⟩ := path_of_added_edge rx hm (absent m good) cyc
    have eqn : p.length + 1 = m := by omega
    exact ⟨p,hp,eqn.symm ▸ hm,eqn.symm ▸ good⟩
  · rintro ⟨p,hp,hl,good⟩ adj
    have hn : s(x,r) ∉ p.edges := by
      rw [Sym2.eq_swap]
      intro h
      have := terminal_edge_short p hp h
      omega
    have cyc := (Walk.cons_isCycle_iff p adj.symm).mpr ⟨hp,hn⟩
    exact absent _ good ((cycleGraph_isContained_iff hl).mpr ⟨x,p.cons adj.symm,cyc,by simp⟩)

end Erdos64MarkedSaturation
