import Erdos64ParallelTerminals
import Erdos64SeparatorOrders

/-! Identifying two distant vertices in a side of a separation. -/
namespace Erdos64DistantSeparator
open SimpleGraph Finset Erdos64TerminalSpectrum Erdos64MarkedEndpoints
open scoped Classical
universe u v
variable {V : Type u}

private theorem close_or_path {G : SimpleGraph V} {a b y z : V}
    (p : G.Walk z y) (hp : p.IsPath) (ha : a ∉ p.support) (hb : b ∉ p.support)
    (az : G.Adj a z) (yb : G.Adj y b) (long : 3 ≤ p.length+2) :
    (a = b → cycleGraph (p.length+2) ⊑ G) ∧ (a ≠ b → PathLength G a b (p.length+2)) := by
  constructor
  · rintro rfl
    let c := Walk.cons az (p.concat yb)
    have hl : c.length = p.length+2 := by simp [c]
    apply (cycleGraph_isContained_iff long).mpr
    refine ⟨a,c,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,hl ▸ long⟩,hl⟩
    change (Walk.cons az (p.concat yb)).tail.IsPath
    rw [Walk.tail_cons]
    exact (Walk.isPath_copy _ _ _).mpr (hp.concat ha yb)
  · intro ab
    refine ⟨Walk.cons az (p.concat yb),(Walk.cons_isPath_iff ..).mpr ⟨hp.concat hb yb,?_⟩,?_⟩
    · simp [Walk.support_concat,ha,ab]
    · simp

/-- The two boundary vertices may have arbitrary degrees and need only two
incident edges in total. All other vertices retain their minimum degree under
identification because the pair has disjoint open neighborhoods. -/
theorem path_of_separated_ports [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (st : s ≠ t) (apart : ¬G.Adj s t) (common : ∀ z, G.Adj s z → ¬G.Adj t z)
    (enough : 2 ≤ G.degree s + G.degree t) (normal : ∀ y, y ≠ s → y ≠ t → 3 ≤ G.degree y)
    (P : ℕ → Prop) (absent : ∀ m, P m → ¬cycleGraph m ⊑ G)
    (oracle : ∀ (J : SimpleGraph {v : V // v ≠ s}) [DecidableRel J.Adj] (z),
      2 ≤ J.degree z → (∀ y ≠ z, 3 ≤ J.degree y) → ∃ m ≥ 3, P m ∧ cycleGraph m ⊑ J) :
    ∃ m, P m ∧ PathLength G s t m := by
  classical
  let Y := {v : V // v ≠ s}
  let a : Y := ⟨t,st.symm⟩
  let H := G.induce {v : V | v ≠ s}
  let J : SimpleGraph Y := {
    Adj := fun x y => H.Adj x y ∨ (x = a ∧ G.Adj s y.val) ∨ (y = a ∧ G.Adj s x.val)
    symm := ⟨by intro x y h; rcases h with h|h|h
                · exact .inl h.symm
                · exact .inr (.inr h)
                · exact .inr (.inl h)⟩
    loopless := ⟨by intro x h; rcases h with h|⟨rfl,h⟩|⟨rfl,h⟩
                    · exact h.ne rfl
                    · exact apart h
                    · exact apart h⟩ }
  let fold (x : V) : Y := if h : x = s then a else ⟨x,h⟩
  have fs : fold s = a := by simp [fold]
  have self {x : V} (h : x ≠ s) : (fold x).val = x := by simp [fold,h]
  have injN (z : V) : Set.InjOn fold (G.neighborFinset z : Set V) := by
    intro x hx y hy eqn
    have zx := (G.mem_neighborFinset ..).mp hx
    have zy := (G.mem_neighborFinset ..).mp hy
    by_cases xs : x = s
    · subst x
      by_contra sy
      have yt : y = t := by
        have h := congrArg Subtype.val eqn
        simpa [fs,self (Ne.symm sy),a] using h.symm
      exact common z zx.symm (yt ▸ zy.symm)
    by_cases ys : y = s
    · subst y
      have xt : x = t := by
        have h := congrArg Subtype.val eqn
        simpa [fs,self xs,a] using h
      exact (common z zy.symm (xt ▸ zx.symm)).elim
    simpa [self xs,self ys] using congrArg Subtype.val eqn
  have mapAdj {x y : V} (h : G.Adj x y) : J.Adj (fold x) (fold y) := by
    by_cases xs : x = s
    · subst x
      exact Or.inr (Or.inl ⟨fs,by simpa [self h.ne.symm] using h⟩)
    by_cases ys : y = s
    · subst y
      exact Or.inr (Or.inr ⟨fs,by simpa [self h.ne] using h.symm⟩)
    exact Or.inl (show G.Adj (fold x).val (fold y).val from by simpa [self xs,self ys] using h)
  have order (x : Y) : G.degree x.val ≤ J.degree x := by
    have fx : fold x.val = x := Subtype.ext (self x.prop)
    exact card_le_card_of_injOn fold
      (fun y hy => (J.mem_neighborFinset ..).mpr (fx ▸ mapAdj ((G.mem_neighborFinset ..).mp hy))) (injN x.val)
  let both : Finset V := G.neighborFinset s ∪ G.neighborFinset t
  have nin (x : V) (h : x ∈ both) : x ≠ s := by
    rintro rfl
    rcases mem_union.mp h with e|e
    · exact ((G.mem_neighborFinset ..).mp e).ne rfl
    · exact apart ((G.mem_neighborFinset ..).mp e).symm
  have counts : both.card = G.degree s + G.degree t := by
    apply card_union_of_disjoint
    exact Finset.disjoint_left.mpr fun x hs ht => common x ((G.mem_neighborFinset ..).mp hs)
      ((G.mem_neighborFinset ..).mp ht)
  have joint : both.card ≤ J.degree a := by
    apply card_le_card_of_injOn fold
    · intro x hx
      apply (J.mem_neighborFinset ..).mpr
      rcases mem_union.mp hx with e|e
      · simpa [fs] using mapAdj ((G.mem_neighborFinset ..).mp e)
      · have ft : fold t = a := Subtype.ext (self st.symm)
        simpa [ft] using mapAdj ((G.mem_neighborFinset ..).mp e)
    · intro x hx y hy h
      simpa [self (nin x hx),self (nin y hy)] using congrArg Subtype.val h
  obtain ⟨m,hm,good,found⟩ := oracle J a (enough.trans (counts ▸ joint)) (fun y ya =>
    (normal y.val y.prop (fun e => ya (Subtype.ext e))).trans (order y))
  obtain ⟨v,c,hc,hlen⟩ := (cycleGraph_isContained_iff hm).mp found
  have old : ¬cycleGraph m ⊑ H := fun e => absent m good (e.trans (Embedding.induce _).isContained)
  have transfer {x y : Y} (p : J.Walk x y) (away : a ∉ p.support) : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
    rintro ⟨z,w⟩ he
    have edge := p.adj_of_mem_edges he
    rcases edge with h|⟨rfl,_⟩|⟨rfl,_⟩
    · exact h
    · exact (away (p.fst_mem_support_of_mem_edges he)).elim
    · exact (away (p.snd_mem_support_of_mem_edges he)).elim
  have atA : a ∈ c.support := by
    by_contra hn
    exact old ((cycleGraph_isContained_iff hm).mpr ⟨v,c.transfer H (transfer c hn),hc.transfer _,by simpa using hlen⟩)
  let d := c.rotate a atA
  have hd : d.IsCycle := hc.rotate atA
  have ld : d.length = m := by simpa [d] using hlen
  obtain ⟨y,ay,p,hp,lp⟩ : ∃ (y : Y) (_ : J.Adj a y) (p : J.Walk y a), p.IsPath ∧ p.length+1=m := by
    generalize eqn : d = d' at hd ld
    cases d' with
    | nil => exact (hd.not_nil .nil).elim
    | cons ay p => exact ⟨_,ay,p,(Walk.cons_isCycle_iff ..).mp hd |>.1,ld⟩
  have extract {z : Y} (az : J.Adj a z) (q : J.Walk z y) (hq : q.IsPath) (omitA : a ∉ q.support)
      (len : q.length+2 = m) : PathLength G s t m := by
    let i := Embedding.induce (G := G) {v : V | v ≠ s}
    let core := (q.transfer H (transfer q omitA)).map i.toHom
    have isPath : core.IsPath := (hq.transfer _).map i.injective
    have cl : core.length = q.length := ((q.transfer H _).length_map i.toHom).trans (q.length_transfer _)
    have away {w : V} (forbid : ∀ z ∈ q.support, z.val ≠ w) : w ∉ core.support := by
      rintro h
      change w ∈ ((q.transfer H _).map i.toHom).support at h
      rw [Walk.support_map,Walk.support_transfer] at h
      obtain ⟨x,hx,e⟩ := List.mem_map.mp h
      exact forbid x hx e
    have ns := away (w := s) (fun z _ => z.prop)
    have nt := away (w := t) (fun z hz e => omitA ((Subtype.ext e : z = a) ▸ hz))
    have side {w : Y} (e : J.Adj a w) : G.Adj s w.val ∨ G.Adj t w.val := by
      have ne := e.ne
      rcases e with h|h|⟨wa,_⟩
      · exact .inr h
      · exact .inl h.2
      · exact (ne wa.symm).elim
    have long : 3 ≤ core.length+2 := by omega
    have fin : core.length+2=m := by omega
    rcases side az with sz|tz <;> rcases side ay with sy|ty
    · exact (absent m good (fin ▸ (close_or_path core isPath ns ns sz sy.symm long).1 rfl)).elim
    · exact fin ▸ (close_or_path core isPath ns nt sz ty.symm long).2 st
    · obtain ⟨w,hw,lw⟩ := (close_or_path core isPath nt ns tz sy.symm long).2 st.symm
      exact ⟨w.reverse,hw.reverse,by rw [Walk.length_reverse,lw,fin]⟩
    · exact (absent m good (fin ▸ (close_or_path core isPath nt nt tz ty.symm long).1 rfl)).elim
  refine ⟨m,good,?_⟩
  have rev : p.reverse.IsPath := hp.reverse
  have length : p.reverse.length+1 = m := by simpa using lp
  generalize eqn : p.reverse = w at rev length
  cases w with
  | nil => simp at length; omega
  | cons az q =>
    obtain ⟨hq,omitA⟩ := (Walk.cons_isPath_iff ..).mp rev
    exact extract az q hq omitA (by simpa using length)

/-- The three lengths ruled out inside the parts. -/
def Found {X : Type*} (G : SimpleGraph X) : Prop := ∃ m, Short m ∧ cycleGraph m ⊑ G

private theorem found_mono {X Y : Type*} {G : SimpleGraph X} {J : SimpleGraph Y}
    (incl : G ⊑ J) (h : Found G) : Found J := by
  obtain ⟨m,good,c⟩ := h
  exact ⟨m,good,c.trans incl⟩

private theorem one_as_set {L : ℕ} (one : OneDefect.{u} L) :
    Erdos64SeparatorOrders.Checked (@Found.{u}) L 1 :=
  Erdos64SeparatorOrders.checked_one (@Found.{u}) L (by
    intro W _ H _ w size low reg
    obtain ⟨m,_,good,c⟩ := one W H w size low reg
    exact ⟨m,good,c⟩)

/-- With distance at least nine, only the length-sixteen option can remain
in an identified side. This includes boundary vertices of degree one. -/
theorem port_path_16 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (st : s ≠ t) (far : ∀ p : G.Walk s t, 9 ≤ p.length)
    (enough : 2 ≤ G.degree s + G.degree t) (normal : ∀ y, y ≠ s → y ≠ t → 3 ≤ G.degree y)
    (absent : ¬Found G) {L : ℕ} (one : OneDefect.{u} L) (small : Fintype.card V ≤ L+1) :
    PathLength G s t 16 := by
  have noedge : ¬G.Adj s t := by
    intro e
    have := far e.toWalk
    simp at this
  have common (z : V) (sz : G.Adj s z) (tz : G.Adj t z) : False := by
    have := far (sz.toWalk.append tz.symm.toWalk)
    simp at this
  have size : Fintype.card {v : V // v ≠ s} = Fintype.card V-1 := by
    classical
    change Fintype.card {v : V // ¬v = s} = _
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  obtain ⟨m,kind,p,hp,len⟩ := path_of_separated_ports G s t st noedge common enough normal Short
    (fun m good c => absent ⟨m,good,c⟩) (fun J _ z => one _ J z (by omega))
  have bound := far p
  rcases kind with rfl|rfl|rfl <;> first | omega | exact ⟨p,hp,len⟩

/-- A side of a two-edge cut retains minimum degree two at each distinct port.
At distance at least eight, closing the ports forces a path of length fifteen. -/
theorem port_path_15 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (st : s ≠ t) (far : ∀ p : G.Walk s t, 8 ≤ p.length)
    (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (normal : ∀ y, y ≠ s → y ≠ t → 3 ≤ G.degree y)
    (absent : ¬Found G) {L : ℕ} (one : OneDefect.{u} L) (small : Fintype.card V ≤ L) :
    PathLength G s t 15 := by
  have noedge : ¬G.Adj s t := by
    intro e
    have := far e.toWalk
    simp at this
  obtain ⟨p,hp,_,good⟩ := (Erdos64MarkedSaturation.marked_neighborhood G Short
    (fun J _ z => one V J z small) (fun m hm c => absent ⟨m,hm,c⟩) s t ds dt normal t st).mp noedge
  have bound := far p
  exact ⟨p,hp,by rcases good with h|h|h <;> omega⟩

private theorem two_boundary_card {V : Type*} [Fintype V] [DecidableEq V] (A B S : Finset V)
    (dis : Disjoint A B) : (A ∪ S).card + (B ∪ S).card ≤ Fintype.card V + S.card := by
  have ih : (A ∪ S) ∩ (B ∪ S) ⊆ S := by
    intro x hx
    obtain ⟨hl,hr⟩ := mem_inter.mp hx
    by_contra hn
    exact disjoint_left.mp dis ((mem_union.mp hl).resolve_right hn) ((mem_union.mp hr).resolve_right hn)
  have counts := card_union_add_card_inter (A ∪ S) (B ∪ S)
  have small := card_le_card ih
  have whole := card_le_univ ((A ∪ S) ∪ (B ∪ S))
  omega

/-- A min-degree-three host with a distant two-vertex cut contains a 32-cycle
unless it already contains a 4-, 8-, or 16-cycle. The order threshold is K+L
for the unrestricted two- and one-defect cutoffs K,L. The two sides need not
be isomorphic or cover the host. -/
theorem vertex_cut [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]
    (minimum : ∀ x, 3 ≤ J.degree x) {K L : ℕ}
    (two : Erdos64SeparatorOrders.Checked (@Found.{u}) K 2) (one : OneDefect.{u} L)
    (size : Fintype.card V ≤ K+L) (s t : V) (st : s ≠ t) (far : 9 ≤ J.dist s t)
    (A B : Finset V) (na : A.Nonempty) (nb : B.Nonempty) (dis : Disjoint A B)
    (sA : s ∉ A) (tA : t ∉ A) (sB : s ∉ B) (tB : t ∉ B)
    (ca : ∀ x ∈ A, J.neighborSet x ⊆ ((A ∪ {s,t} : Finset V) : Set V))
    (cb : ∀ x ∈ B, J.neighborSet x ⊆ ((B ∪ {s,t} : Finset V) : Set V))
    (bad : ¬Found J) : cycleGraph 32 ⊑ J := by
  classical
  let S : Finset V := {s,t}
  have s2 : S.card = 2 := card_pair st
  have lower (D : Finset V) (ne : D.Nonempty)
      (closed : ∀ x ∈ D, J.neighborSet x ⊆ ((D ∪ S : Finset V) : Set V)) : K < (D ∪ S).card :=
    Erdos64SeparatorOrders.side_order J (@Found.{u}) (fun h p => found_mono h p) bad minimum
      (by decide) two D S ne s2.le closed
  have tot := two_boundary_card A B S dis
  have la := lower A na ca
  have lb := lower B nb cb
  have route (D : Finset V) (ne : D.Nonempty) (sd : s ∉ D) (td : t ∉ D)
      (closed : ∀ x ∈ D, J.neighborSet x ⊆ ((D ∪ S : Finset V) : Set V))
      (upper : (D ∪ S).card ≤ L+1) :
      ∃ p : J.Walk s t, p.IsPath ∧ p.length=16 ∧ ∀ z ∈ p.support, z ∈ D ∪ S := by
    let C := D ∪ S
    let G := J.induce (C : Set V)
    let a : (C : Set V) := ⟨s,mem_union_right _ (mem_insert_self ..)⟩
    let b : (C : Set V) := ⟨t,mem_union_right _ (by simp [S])⟩
    let f := (Embedding.induce (G := J) (C : Set V)).toCopy
    have touch (u v : V) (neq : u ≠ v) (free : u ∉ D) (pair : S = {u,v}) :
        ∃ x ∈ D, J.Adj u x := by
      by_contra! no
      have closed' (x : V) (hx : x ∈ D) : J.neighborSet x ⊆ ((D ∪ {v} : Finset V) : Set V) := by
        intro y hy
        rcases mem_union.mp (closed x hx hy) with h|h
        · exact mem_union_left _ h
        · rw [pair,mem_insert,mem_singleton] at h
          rcases h with rfl|rfl
          · exact (no x hx (J.adj_symm hy)).elim
          · exact mem_union_right _ (mem_singleton_self _)
      have cnt := Erdos64SeparatorOrders.side_order J (@Found.{u}) (fun h p => found_mono h p)
        bad minimum (by decide) (one_as_set one) D {v} ne (by simp) closed'
      have smaller : (D ∪ {v}).card + 1 = (D ∪ S).card := by
        rw [pair,show D ∪ {u,v} = insert u (D ∪ {v}) by ext; simp,
          card_insert_of_notMem (by simp [free,neq])]
      omega
    obtain ⟨x,hx,sx⟩ := touch s t st sd rfl
    obtain ⟨y,hy,ty⟩ := touch t s st.symm td (by simp [S,pair_comm])
    have oa : 0 < G.degree a :=
      (show G.Adj a ⟨x,mem_union_left _ hx⟩ from sx).degree_pos_left
    have ob : 0 < G.degree b :=
      (show G.Adj b ⟨y,mem_union_left _ hy⟩ from ty).degree_pos_left
    have normal (z : (C : Set V)) (za : z ≠ a) (zb : z ≠ b) : 3 ≤ G.degree z := by
      have zd : z.val ∈ D := (mem_union.mp z.prop).resolve_right (by
        simp [S,show z.val ≠ s from fun h => za (Subtype.ext h),
          show z.val ≠ t from fun h => zb (Subtype.ext h)])
      have eqn := degree_induce_of_neighborSet_subset (G := J) (s := (C : Set V)) (v := z) (closed z.val zd)
      exact (minimum _).trans (eqn.symm.le.trans ((congrArg (@SimpleGraph.degree _ G z) (Subsingleton.elim _ _)).le))
    have sizeG : Fintype.card (C : Set V) ≤ L+1 := by simpa [C] using upper
    have hpath := port_path_16 G a b (fun h => st (congrArg Subtype.val h))
      (fun p => by
        have d := dist_le (p.map f.toHom)
        change J.dist s t ≤ (p.map f.toHom).length at d
        exact far.trans (d.trans_eq (p.length_map f.toHom))) (by omega) normal
      (fun h => bad (found_mono ⟨f⟩ h)) one sizeG
    obtain ⟨p,hp,len,contains⟩ := Erdos64ParallelTerminals.mapped_path f (show f a = s from rfl)
      (show f b = t from rfl) hpath
    refine ⟨p,hp,len,?_⟩
    intro z hz
    obtain ⟨x,hx⟩ := contains z hz
    exact hx ▸ x.prop
  obtain ⟨p,hp,l₁,sideA⟩ := route A na sA tA ca (by omega)
  obtain ⟨q,hq,l₂,sideB⟩ := route B nb sB tB cb (by omega)
  have cyc := Erdos64ParallelTerminals.cycle_of_routes p q hp hq (by
    intro z zp zq
    have sa := mem_union.mp (sideA z zp)
    have sb := mem_union.mp (sideB z zq)
    have hz : z ∈ S := Or.elim sa (fun ha => sb.resolve_left (fun hb => disjoint_left.mp dis ha hb)) id
    simpa [S] using hz) (by omega) (by omega)
  rw [l₁,l₂] at cyc
  exact cyc

/-- Two disjoint pieces joined by a pair of cut edges. Each pair of ports is
distinct and has distance at least eight in its own piece. No host symmetry is
required, and the host may contain additional vertices and edges. -/
theorem edge_cut {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V]
    (J : SimpleGraph V) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (a b : V₁) (c d : V₂)
    (ab : a ≠ b) (cd : c ≠ d) (ds₁ : 2 ≤ G₁.degree a) (dt₁ : 2 ≤ G₁.degree b)
    (ds₂ : 2 ≤ G₂.degree c) (dt₂ : 2 ≤ G₂.degree d)
    (ord₁ : ∀ y, y ≠ a → y ≠ b → 3 ≤ G₁.degree y) (ord₂ : ∀ y, y ≠ c → y ≠ d → 3 ≤ G₂.degree y)
    (far₁ : ∀ p : G₁.Walk a b, 8 ≤ p.length) (far₂ : ∀ p : G₂.Walk c d, 8 ≤ p.length)
    (f : G₁.Copy J) (g : G₂.Copy J) (dis : ∀ x y, f x ≠ g y)
    (link₁ : J.Adj (f a) (g c)) (link₂ : J.Adj (f b) (g d))
    {K L : ℕ} (two : Erdos64SeparatorOrders.Checked (@Found.{u}) K 2) (one : OneDefect.{u} L)
    (size : Fintype.card V ≤ K+L+1) (bad : ¬Found J) : cycleGraph 32 ⊑ J := by
  classical
  have low {X : Type u} [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (u v : X)
      (du : 2 ≤ H.degree u) (dv : 2 ≤ H.degree v) (normal : ∀ y, y ≠ u → y ≠ v → 3 ≤ H.degree y)
      (copy : H.Copy J) : K < Fintype.card X := by
    by_contra! small
    apply bad (found_mono ⟨copy⟩ (two X H {u,v} (by have := H.degree_lt_card_verts u; omega) small
      (by exact (card_insert_le ..).trans (by simp)) ?_ ?_))
    · intro x
      by_cases xu : x = u
      · subst x; exact du
      by_cases xv : x = v
      · subst x; exact dv
      · exact le_trans (by decide : 2 ≤ 3) (normal x xu xv)
    · intro x h
      simp only [mem_insert,mem_singleton,not_or] at h
      exact normal x h.1 h.2
  have lo₁ := low G₁ a b ds₁ dt₁ ord₁ f
  have lo₂ := low G₂ c d ds₂ dt₂ ord₂ g
  have injective : Function.Injective (Sum.elim (fun x => f x) (fun y => g y)) := by
    rintro (x|y) (x'|y') e
    · exact congrArg Sum.inl (f.injective e)
    · exact (dis x y' e).elim
    · exact (dis x' y e.symm).elim
    · exact congrArg Sum.inr (g.injective e)
  have total := Fintype.card_le_of_injective _ injective
  rw [Fintype.card_sum] at total
  have h₁ := port_path_15 G₁ a b ab far₁ ds₁ dt₁ ord₁ (fun h => bad (found_mono ⟨f⟩ h)) one (by omega)
  have h₂ := port_path_15 G₂ c d cd far₂ ds₂ dt₂ ord₂ (fun h => bad (found_mono ⟨g⟩ h)) one (by omega)
  obtain ⟨p,hp,lp,ps⟩ := Erdos64ParallelTerminals.mapped_path f rfl rfl h₁
  obtain ⟨q,hq,lq,qs⟩ := Erdos64ParallelTerminals.mapped_path g rfl rfl h₂
  have cyc := Erdos64ParallelTerminals.cycle_across_links p q hp hq (f.injective.ne ab) link₁ link₂
    (by intro z zp zq
        obtain ⟨x,hx⟩ := ps z zp
        obtain ⟨y,hy⟩ := qs z zq
        exact dis x y (hx.trans hy.symm)) (by omega)
  rw [lp,lq] at cyc
  exact cyc

end Erdos64DistantSeparator
