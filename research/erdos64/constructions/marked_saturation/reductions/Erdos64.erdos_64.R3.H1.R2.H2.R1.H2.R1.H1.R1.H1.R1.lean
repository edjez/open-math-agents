import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Closing an incident nonedge at either mark repairs one degree defect. -/
namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1
open SimpleGraph
universe u
variable {V : Type u}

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


/-- Every graph through order 21 with a single possible exception to minimum degree three. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : V),
    Fintype.card V ≤ 21 → 2 ≤ G.degree z → (∀ x, x ≠ z → 3 ≤ G.degree x) →
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G

/-- Two genuine degree-two marks. From each one, every nonneighbor is the end
of a simple path with length 3, 7, or 15. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    3 ≤ Fintype.card V → Fintype.card V ≤ 21 → a ≠ b →
    G.degree a = 2 → G.degree b = 2 → (∀ x, x ≠ a → x ≠ b → 3 ≤ G.degree x) →
    (∀ z, z = a ∨ z = b → ∀ x, z ≠ x →
      (¬G.Adj z x ↔ ∃ p : G.Walk z x, p.IsPath ∧ (p.length = 3 ∨ p.length = 7 ∨ p.length = 15))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro one two V _ G _ D low size cap floor other
  by_contra bad
  have no4 : ¬cycleGraph 4 ⊑ G := fun h => bad ⟨2,by decide,h⟩
  have no8 : ¬cycleGraph 8 ⊑ G := fun h => bad ⟨3,by decide,h⟩
  have no16 : ¬cycleGraph 16 ⊑ G := fun h => bad ⟨4,by decide,h⟩
  have norepair (z : V) : ¬ (∀ x, x ≠ z → 3 ≤ G.degree x) := by
    intro h
    exact (one V G z size (floor z) h).elim no4 (fun alt => alt.elim no8 no16)
  let e : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a,_,ha⟩ := not_forall.mp (norepair (Classical.choice e)) |>.imp (fun x h => by
    push Not at h
    exact h)
  obtain ⟨b,ba,hb⟩ := not_forall.mp (norepair a) |>.imp (fun x h => by
    push Not at h
    exact h)
  have da : G.degree a = 2 := by have := floor a; omega
  have db : G.degree b = 2 := by have := floor b; omega
  have mema : a ∈ D := by_contra fun h => (Nat.not_le.mpr ha) (other a h)
  have memb : b ∈ D := by_contra fun h => (Nat.not_le.mpr hb) (other b h)
  have pair : ({a,b} : Finset V) = D := Finset.eq_of_subset_of_card_le
    (by intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption) (by simpa [ba.symm] using cap)
  have usual (x : V) (xa : x ≠ a) (xb : x ≠ b) : 3 ≤ G.degree x :=
    other x (by simp [← pair,xa,xb])
  apply bad (two V G a b low size ba.symm da db usual ?_)
  have at_mark (u v : V) (mainDegree : G.degree u = 2)
      (regular : ∀ x, x ≠ u → x ≠ v → 3 ≤ G.degree x) (x : V) (ux : u ≠ x) :
      ¬G.Adj u x ↔ ∃ p : G.Walk u x, p.IsPath ∧ (p.length = 3 ∨ p.length = 7 ∨ p.length = 15) := by
    constructor
    · intro nonedge
      let J := G ⊔ edge u x
      have grow : J.neighborFinset u = insert x (G.neighborFinset u) := by
        ext y
        simp [J,mem_neighborFinset,edge_adj,ux,eq_comm,or_comm]
        grind
      have inherit (y : V) : G.degree y ≤ J.degree y := by
        apply Finset.card_le_card
        intro z hz
        exact (J.mem_neighborFinset ..).mpr (Or.inl ((G.mem_neighborFinset ..).mp hz))
      have unew : 3 ≤ J.degree u := by
        rw [← card_neighborFinset_eq_degree,grow,Finset.card_insert_of_notMem]
        · simp [card_neighborFinset_eq_degree,mainDegree]
        · simpa [mem_neighborFinset] using nonedge
      have all (y : V) (ny : y ≠ v) : 3 ≤ J.degree y := by
        by_cases yu : y = u
        · subst y; exact unew
        · exact (regular y yu ny).trans (inherit y)
      rcases one V J v size ((floor v).trans (inherit v)) all with h|h|h
      · obtain ⟨p,hp,len⟩ := path_of_added_edge ux (by decide) no4 h
        exact ⟨p,hp,.inl len⟩
      · obtain ⟨p,hp,len⟩ := path_of_added_edge ux (by decide) no8 h
        exact ⟨p,hp,.inr (.inl len)⟩
      · obtain ⟨p,hp,len⟩ := path_of_added_edge ux (by decide) no16 h
        exact ⟨p,hp,.inr (.inr len)⟩
    · rintro ⟨p,hp,len⟩ adj
      have hn : s(x,u) ∉ p.edges := by
        rw [Sym2.eq_swap]
        intro h
        have := terminal_edge_short p hp h
        omega
      have cyc := (Walk.cons_isCycle_iff p adj.symm).mpr ⟨hp,hn⟩
      rcases len with len|len|len
      · exact no4 ((cycleGraph_isContained_iff (by decide)).mpr ⟨x,p.cons adj.symm,cyc,by simp [len]⟩)
      · exact no8 ((cycleGraph_isContained_iff (by decide)).mpr ⟨x,p.cons adj.symm,cyc,by simp [len]⟩)
      · exact no16 ((cycleGraph_isContained_iff (by decide)).mpr ⟨x,p.cons adj.symm,cyc,by simp [len]⟩)
  intro z marked
  rcases marked with rfl|rfl
  · exact at_mark _ _ da usual
  · exact at_mark _ _ db (fun x h₁ h₂ => usual x h₂ h₁)

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1
