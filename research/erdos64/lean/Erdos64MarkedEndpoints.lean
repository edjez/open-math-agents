import Erdos64TerminalIdentification
import Erdos64MarkedSaturation

/-! Both path parities from a degree-two mark to every other vertex. -/
namespace Erdos64MarkedEndpoints
open SimpleGraph Finset Erdos64TerminalSpectrum
open scoped Classical
universe u
variable {V : Type u}

private theorem extend {G : SimpleGraph V} {s : V} {a x : {v : V // v ≠ s}}
    (p : (G.induce {v | v ≠ s}).Walk a x) (hp : p.IsPath) (h : G.Adj x.val s) :
    PathLength G a.val s (p.length+1) := by
  let f := Embedding.induce (G := G) {v : V | v ≠ s}
  let q := p.map f.toHom
  have away : s ∉ q.support := by
    intro hs
    obtain ⟨y, _, hy⟩ := List.mem_map.mp ((p.support_map f.toHom) ▸ hs)
    exact y.prop hy
  exact ⟨q.concat h,(hp.map f.injective).concat away h,(q.length_concat h).trans (by simp [q])⟩

private theorem drop_counts [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (x : {v : V // v ≠ s}) :
    let H := G.induce {v : V | v ≠ s}
    G.degree x.val ≤ H.degree x + 1 ∧ (¬G.Adj x.val s → G.degree x.val = H.degree x) := by
  classical
  have h := G.map_neighborFinset_induce (s := {v : V | v ≠ s}) x
  have eq : G.neighborFinset x.val ∩ ({v : V | v ≠ s} : Set V).toFinset =
      (G.neighborFinset x.val).erase s := by ext y; simp [and_comm]
  rw [eq] at h
  have cnt := congrArg Finset.card h
  rw [card_map,card_neighborFinset_eq_degree] at cnt
  constructor
  · by_cases hs : s ∈ G.neighborFinset x.val
    · have := card_erase_add_one hs
      rw [card_neighborFinset_eq_degree] at this
      omega
    · rw [erase_eq_of_notMem hs,card_neighborFinset_eq_degree] at cnt
      omega
  · intro miss
    have ns : s ∉ G.neighborFinset x.val := fun hm => miss ((G.mem_neighborFinset ..).mp hm)
    rw [erase_eq_of_notMem ns,card_neighborFinset_eq_degree] at cnt
    exact cnt.symm

private theorem fresh_degree [Fintype V] (H K : SimpleGraph V)
    [DecidableRel H.Adj] [DecidableRel K.Adj] {a b : V}
    (sub : H ≤ K) (old : ¬H.Adj a b) (new : K.Adj a b) : H.degree a + 1 ≤ K.degree a := by
  classical
  have incl : insert b (H.neighborFinset a) ⊆ K.neighborFinset a := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact (K.mem_neighborFinset ..).mpr new
    · exact (K.mem_neighborFinset ..).mpr (sub ((H.mem_neighborFinset ..).mp h))
  have := card_le_card incl
  rwa [card_insert_of_notMem (fun h => old ((H.mem_neighborFinset ..).mp h)),
    card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at this

/-- The target may itself be a neighbor of the mark. Then one redirected edge
collapses and the other is the fresh edge of the suppressed two-edge path. -/
private theorem identified_path (G : SimpleGraph V) (s : V) (a b c : {v : V // v ≠ s})
    (bc : b ≠ c) (sb : G.Adj s b.val) (sc : G.Adj s c.val)
    {m : ℕ} (hm : 3 ≤ m) (absent : ¬cycleGraph m ⊑ G)
    (cyc : cycleGraph m ⊑ (G.induce {x | x ≠ s} ⊔ edge a b ⊔ edge a c)) :
    PathLength G s a.val m := by
  let H := G.induce {x : V | x ≠ s}
  have old : ¬cycleGraph m ⊑ H := fun h => absent (h.trans (Embedding.induce _).isContained)
  have one {z : {v : V // v ≠ s}} (az : a ≠ z) (sz : G.Adj s z.val)
      (h : cycleGraph m ⊑ (H ⊔ edge a z)) : PathLength G a.val s m := by
    obtain ⟨p,hp,len⟩ := path_of_added_edge az hm old h
    have path := extend p hp sz.symm
    exact (show p.length+1 = m by omega) ▸ path
  have path : PathLength G a.val s m := by
    by_cases ab : a = b
    · subst b
      exact one bc sc (by simpa [H] using cyc)
    by_cases ac : a = c
    · subst c
      exact one ab sb (by simpa [H] using cyc)
    exact Erdos64TerminalIdentification.path_of_identification G s a b c ab ac sb sc hm absent cyc
  obtain ⟨p,hp,hl⟩ := path
  exact ⟨p.reverse,hp.reverse,by simpa using hl⟩

/-- With no common neighbor, identification with an arbitrary vertex preserves
the degree of every surviving vertex as a lower bound. Only the original second
mark can remain below degree three. The oracle is needed on exactly h−1 vertices. -/
theorem path_to_vertex_of_no_common [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s r x : V) (rs : r ≠ s) (xs : x ≠ s) (ds : G.degree s = 2) (dr : 2 ≤ G.degree r)
    (regular : ∀ y, y ≠ s → y ≠ r → 3 ≤ G.degree y)
    (noCommon : ∀ z, G.Adj s z → ¬G.Adj x z) (P : ℕ → Prop)
    (absent : ∀ m, P m → ¬cycleGraph m ⊑ G)
    (oracle : ∀ (J : SimpleGraph {v : V // v ≠ s}) [DecidableRel J.Adj] (w),
      2 ≤ J.degree w → (∀ y ≠ w, 3 ≤ J.degree y) → ∃ m ≥ 3, P m ∧ cycleGraph m ⊑ J) :
    ∃ m, P m ∧ PathLength G s x m := by
  classical
  obtain ⟨u,v,uv,pair⟩ := card_eq_two.mp ((G.card_neighborFinset_eq_degree s).trans ds)
  have mem (z : V) : G.Adj s z ↔ z = u ∨ z = v := by rw [← G.mem_neighborFinset,pair]; simp
  have su := (mem u).mpr (Or.inl rfl)
  have sv := (mem v).mpr (Or.inr rfl)
  let Y := {v : V // v ≠ s}
  let a : Y := ⟨x,xs⟩
  let b : Y := ⟨u,su.ne.symm⟩
  let c : Y := ⟨v,sv.ne.symm⟩
  let w : Y := ⟨r,rs⟩
  let H := G.induce {y : V | y ≠ s}
  let J := H ⊔ edge a b ⊔ edge a c
  have sub : H ≤ J := le_trans le_sup_left le_sup_left
  have bc : b ≠ c := fun e => uv (congrArg Subtype.val e)
  have link (y : Y) (near : G.Adj s y.val) (ne : a ≠ y) : J.Adj a y := by
    rcases (mem y.val).mp near with h|h
    · obtain rfl : y = b := Subtype.ext h
      exact Or.inl (Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,ne⟩))
    · obtain rfl : y = c := Subtype.ext h
      exact Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,ne⟩)
  have preserve (y : Y) : G.degree y.val ≤ J.degree y := by
    have bound := drop_counts G s y
    by_cases near : G.Adj s y.val
    · apply bound.1.trans
      by_cases same : y = a
      · subst y
        by_cases ab : a = b
        · have ac : a ≠ c := fun eqn => bc (ab.symm.trans eqn)
          exact fresh_degree H J sub (show ¬H.Adj a c from noCommon _ sv) (link c sv ac)
        · exact fresh_degree H J sub (show ¬H.Adj a b from noCommon _ su) (link b su ab)
      · exact fresh_degree H J sub (show ¬H.Adj y a from fun h => noCommon _ near h.symm)
          (link y near (Ne.symm same)).symm
    · exact (bound.2 (fun h => near h.symm)).le.trans (H.degree_le_of_le sub)
  obtain ⟨m,hm,good,cyc⟩ := oracle J w (dr.trans (preserve w)) (by
    intro y ne
    exact (regular y.val y.prop (fun h => ne (Subtype.ext h))).trans (preserve y))
  exact ⟨m,good,identified_path G s a b c bc su sv hm (absent m good) cyc⟩

def Short (m : ℕ) : Prop := m = 4 ∨ m = 8 ∨ m = 16

/-- The one-defect finite claim. Its numerical cap can be supplied independently. -/
def OneDefect (L : ℕ) : Prop :=
  ∀ (W : Type u) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj] (w : W),
    Fintype.card W ≤ L → 2 ≤ J.degree w → (∀ y ≠ w, 3 ≤ J.degree y) →
    ∃ m ≥ 3, Short m ∧ cycleGraph m ⊑ J

private theorem one_step {G : SimpleGraph V} {s x : V} (h : G.Adj s x) : PathLength G s x 1 := by
  exact ⟨h.toWalk,by simp [h.ne],by simp⟩

private theorem two_steps {G : SimpleGraph V} {s z x : V} (sx : s ≠ x)
    (h : G.Adj s z) (h' : G.Adj x z) : PathLength G s x 2 := by
  exact ⟨Walk.cons h h'.symm.toWalk,by simp [Walk.cons_isPath_iff,h.ne,sx,h'.ne.symm],by simp⟩

private theorem odd_nonedge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s r x : V) (xs : x ≠ s) (ds : G.degree s = 2) (dr : 2 ≤ G.degree r)
    (regular : ∀ y, y ≠ s → y ≠ r → 3 ≤ G.degree y)
    (absent : ∀ m, Short m → ¬cycleGraph m ⊑ G)
    {L : ℕ} (one : OneDefect.{u} L) (size : Fintype.card V ≤ L) (away : ¬G.Adj s x) :
    ∃ m, Short (m+1) ∧ PathLength G s x m := by
  obtain ⟨p,hp,_,good⟩ := (Erdos64MarkedSaturation.marked_neighborhood G Short
    (fun J _ w => one V J w size) absent s r ds.ge dr regular x xs.symm).mp away
  exact ⟨p.length,good,p,hp,rfl⟩

/-- Identification uses a one-defect census one order below the host. -/
theorem short_path_of_no_common [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s r x : V) (rs : r ≠ s) (xs : x ≠ s) (ds : G.degree s = 2) (dr : 2 ≤ G.degree r)
    (regular : ∀ y, y ≠ s → y ≠ r → 3 ≤ G.degree y)
    (absent : ∀ m, Short m → ¬cycleGraph m ⊑ G)
    {L : ℕ} (one : OneDefect.{u} L) (size : Fintype.card V ≤ L+1)
    (noCommon : ∀ z, G.Adj s z → ¬G.Adj x z) : ∃ m, Short m ∧ PathLength G s x m := by
  have count : Fintype.card {v : V // v ≠ s} = Fintype.card V - 1 := by
    change Fintype.card {v : V // ¬v = s} = _
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  exact path_to_vertex_of_no_common G s r x rs xs ds dr regular noCommon Short absent
    (fun J _ w => one _ J w (by omega))

/-- Every edge at s belongs to an odd cycle of length 3, 5, 9, or 17.
This uses the even-path test alone, at one order above the census cap. -/
theorem odd_cycle_at_mark [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s r x : V) (rs : r ≠ s) (ds : G.degree s = 2) (dr : 2 ≤ G.degree r)
    (regular : ∀ y, y ≠ s → y ≠ r → 3 ≤ G.degree y)
    (absent : ∀ m, Short m → ¬cycleGraph m ⊑ G)
    {L : ℕ} (one : OneDefect.{u} L) (size : Fintype.card V ≤ L+1) (sx : G.Adj s x) :
    ∃ c : G.Walk s s, c.IsCycle ∧ s(s,x) ∈ c.edges ∧ c.length ∈ ([3,5,9,17] : List ℕ) := by
  classical
  obtain ⟨m,good,p,hp,lp⟩ : ∃ m, (m = 2 ∨ Short m) ∧ PathLength G s x m := by
    by_cases near : ∃ z, G.Adj s z ∧ G.Adj x z
    · obtain ⟨z,sz,xz⟩ := near
      exact ⟨2,.inl rfl,two_steps sx.ne sz xz⟩
    · push Not at near
      obtain ⟨m,hm,h⟩ := short_path_of_no_common G s r x rs sx.ne.symm ds dr regular absent one size near
      exact ⟨m,.inr hm,h⟩
  let c := Walk.cons sx p.reverse
  have len : c.length = m+1 := by simp [c,lp]
  have long : 3 ≤ c.length := by rw [len]; rcases good with h|(h|h|h) <;> omega
  refine ⟨c,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,long⟩,by simp [c],?_⟩
  · change (Walk.cons sx p.reverse).tail.IsPath
    rw [Walk.tail_cons]
    exact (Walk.isPath_copy _ _ _).mpr hp.reverse
  · rcases good with rfl|(rfl|rfl|rfl) <;> simp [len]

/-- Every vertex other than the mark is reachable by simple paths of BOTH
parities: even length 2, 4, 8, or 16, and odd length 1, 3, 7, or 15. -/
theorem all_endpoints [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s r : V) (rs : r ≠ s) (ds : G.degree s = 2) (dr : 2 ≤ G.degree r)
    (regular : ∀ y, y ≠ s → y ≠ r → 3 ≤ G.degree y)
    (absent : ∀ m, Short m → ¬cycleGraph m ⊑ G)
    {L : ℕ} (one : OneDefect.{u} L) (size : Fintype.card V ≤ L) (x : V) (xs : x ≠ s) :
    (∃ m, (m = 2 ∨ Short m) ∧ PathLength G s x m) ∧
    ∃ m, (m = 1 ∨ Short (m+1)) ∧ PathLength G s x m := by
  classical
  constructor
  · by_cases near : ∃ z, G.Adj s z ∧ G.Adj x z
    · obtain ⟨z,sz,xz⟩ := near
      exact ⟨2,.inl rfl,two_steps xs.symm sz xz⟩
    · push Not at near
      obtain ⟨m,hm,hp⟩ := short_path_of_no_common G s r x rs xs ds dr regular absent one (by omega) near
      exact ⟨m,.inr hm,hp⟩
  · by_cases adj : G.Adj s x
    · exact ⟨1,.inl rfl,one_step adj⟩
    · obtain ⟨m,hm,hp⟩ := odd_nonedge G s r x xs ds dr regular absent one size adj
      exact ⟨m,.inr hm,hp⟩

/-- At most seven vertices can be the mark, a neighbor, or a neighbor's
neighbor when the two neighbors of the mark are cubic. All other endpoints have
the stronger even lengths 4, 8, or 16 AND odd lengths 3, 7, or 15. -/
theorem many_long_endpoints [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s r : V) (rs : r ≠ s) (ds : G.degree s = 2) (dr : 2 ≤ G.degree r)
    (regular : ∀ y, y ≠ s → y ≠ r → 3 ≤ G.degree y)
    (cubic : ∀ z, G.Adj s z → G.degree z ≤ 3)
    (absent : ∀ m, Short m → ¬cycleGraph m ⊑ G)
    {L : ℕ} (one : OneDefect.{u} L) (size : Fintype.card V ≤ L) :
    ∃ F : Finset V, Fintype.card V - 7 ≤ F.card ∧ ∀ x ∈ F, x ≠ s ∧
      (∃ m, Short m ∧ PathLength G s x m) ∧ (∃ m, Short (m+1) ∧ PathLength G s x m) := by
  classical
  obtain ⟨u,v,uv,pair⟩ := card_eq_two.mp ((G.card_neighborFinset_eq_degree s).trans ds)
  have mem (z : V) : G.Adj s z ↔ z = u ∨ z = v := by rw [← G.mem_neighborFinset,pair]; simp
  have su := (mem u).mpr (Or.inl rfl)
  have sv := (mem v).mpr (Or.inr rfl)
  let next (z : V) := (G.neighborFinset z).erase s
  let B := (insert s (G.neighborFinset s) ∪ next u) ∪ next v
  have small (z : V) (sz : G.Adj s z) : (next z).card ≤ 2 := by
    have cap := cubic z sz
    dsimp [next]
    rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr sz.symm),card_neighborFinset_eq_degree]
    omega
  have cardB : B.card ≤ 7 := by
    have first := card_insert_le s (G.neighborFinset s)
    rw [card_neighborFinset_eq_degree,ds] at first
    have second := card_union_le (insert s (G.neighborFinset s)) (next u)
    have third := card_union_le (insert s (G.neighborFinset s) ∪ next u) (next v)
    have := small u su
    have := small v sv
    dsimp [B]
    omega
  refine ⟨Bᶜ,by rw [card_compl]; omega,?_⟩
  intro x outside
  have away : x ∉ B := mem_compl.mp outside
  have xs : x ≠ s := by
    rintro rfl
    exact away (mem_union_left _ (mem_union_left _ (mem_insert_self ..)))
  have adj : ¬G.Adj s x := fun h =>
    away (mem_union_left _ (mem_union_left _ (mem_insert_of_mem ((G.mem_neighborFinset ..).mpr h))))
  have common : ∀ z, G.Adj s z → ¬G.Adj x z := by
    intro z sz xz
    have step : x ∈ next z := mem_erase.mpr ⟨xs,(G.mem_neighborFinset ..).mpr xz.symm⟩
    rcases (mem z).mp sz with rfl|rfl
    · exact away (mem_union_left _ (mem_union_right _ step))
    · exact away (mem_union_right _ step)
  exact ⟨xs,short_path_of_no_common G s r x rs xs ds dr regular absent one (by omega) common,
    odd_nonedge G s r x xs ds dr regular absent one size adj⟩

end Erdos64MarkedEndpoints
