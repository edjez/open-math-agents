import Erdos64MarkedEndpoints

/-! Dyadic cycles from terminal paths in two copies or four distinct branches. -/
namespace Erdos64ParallelTerminals
open SimpleGraph Erdos64MarkedEndpoints Erdos64TerminalSpectrum
open scoped Classical
universe u v
variable {V : Type u} {W : Type v}

private theorem start_not_tail {G : SimpleGraph V} {s t : V} (p : G.Walk s t) (hp : p.IsPath) :
    s ∉ p.support.tail := by
  have nodup := hp.support_nodup
  rw [← p.cons_tail_support] at nodup
  exact (List.nodup_cons.mp nodup).1

/-- Two internally disjoint simple routes form a cycle of their summed lengths.
One route may be the edge between their terminals. -/
theorem cycle_of_routes {G : SimpleGraph V} {s t : V} (p q : G.Walk s t)
    (hp : p.IsPath) (hq : q.IsPath)
    (only : ∀ z ∈ p.support, z ∈ q.support → z = s ∨ z = t)
    (long : 3 ≤ p.length + q.length) (nontrivial : 1 < p.length ∨ 1 < q.length) :
    cycleGraph (p.length + q.length) ⊑ G := by
  have dis : p.support.tail.Disjoint q.reverse.support.tail := by
    intro z hz hz'
    have h₁ := List.tail_subset _ hz
    have h₂ : z ∈ q.support := by simpa using List.tail_subset _ hz'
    rcases only z h₁ h₂ with rfl|rfl
    · exact start_not_tail p hp hz
    · exact start_not_tail q.reverse hq.reverse hz'
  exact (cycleGraph_isContained_iff long).mpr
    ⟨s,p.append q.reverse,hp.isCycle_append hq.reverse dis (by simpa using nontrivial),by simp⟩

theorem mapped_path {G : SimpleGraph V} {J : SimpleGraph W}
    (f : G.Copy J) {a b : V} {s t : W} (fa : f a = s) (fb : f b = t)
    {n : ℕ} (h : PathLength G a b n) :
    ∃ p : J.Walk s t, p.IsPath ∧ p.length = n ∧ ∀ z ∈ p.support, ∃ x, f x = z := by
  obtain ⟨q,hq,len⟩ := h
  let p := (q.map f.toHom).copy fa fb
  refine ⟨p,by simpa [p] using hq.map f.injective,by simpa [p] using len,?_⟩
  intro z hz
  obtain ⟨x,_,e⟩ := List.mem_map.mp (by simpa [p] using hz)
  exact ⟨x,e⟩

private theorem short_lifts {n : ℕ} (short : Short n) {J : SimpleGraph W}
    (cyc : cycleGraph (n+n) ⊑ J) : cycleGraph 8 ⊑ J ∨ cycleGraph 16 ⊑ J ∨ cycleGraph 32 ⊑ J := by
  rcases short with rfl|rfl|rfl
  · exact .inl cyc
  · exact .inr (.inl cyc)
  · exact .inr (.inr cyc)

theorem seen {G : SimpleGraph V} {J : SimpleGraph W} (f : G.Copy J)
    (no : ¬(cycleGraph 4 ⊑ J ∨ cycleGraph 8 ⊑ J ∨ cycleGraph 16 ⊑ J ∨ cycleGraph 32 ⊑ J)) :
    ∀ m, Short m → ¬cycleGraph m ⊑ G := by
  rintro m (rfl|rfl|rfl) c
  · exact no (.inl (c.trans ⟨f⟩))
  · exact no (.inr (.inl (c.trans ⟨f⟩)))
  · exact no (.inr (.inr (.inl (c.trans ⟨f⟩))))

/-- Two copies meet exactly at the corresponding marked vertices. An even
terminal path in one copy gives a dyadic cycle using both copies. The case of
adjacent marks is included, and an ambient graph may contain further edges. -/
theorem copies_meeting_at_marks [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (ab : a ≠ b) (da : G.degree a = 2) (db : 2 ≤ G.degree b)
    (normal : ∀ x, x ≠ a → x ≠ b → 3 ≤ G.degree x)
    {L : ℕ} (small : Fintype.card V ≤ L+1) (one : OneDefect.{u} L)
    (J : SimpleGraph W) (f g : G.Copy J) (left : f a = g a) (right : f b = g b)
    (overlap : ∀ x y, f x = g y → x = a ∨ x = b) :
    cycleGraph 4 ⊑ J ∨ cycleGraph 8 ⊑ J ∨ cycleGraph 16 ⊑ J ∨ cycleGraph 32 ⊑ J := by
  classical
  by_contra no
  obtain ⟨n,kind,path⟩ : ∃ n, (n = 2 ∨ Short n) ∧ PathLength G a b n := by
    by_cases near : ∃ z, G.Adj a z ∧ G.Adj b z
    · obtain ⟨z,az,bz⟩ := near
      exact ⟨2,.inl rfl,Walk.cons az bz.symm.toWalk,by simp [Walk.cons_isPath_iff,az.ne,bz.ne.symm,ab],by simp⟩
    · push Not at near
      obtain ⟨n,kind,path⟩ := short_path_of_no_common G a b b ab.symm ab.symm da db normal
        (seen f no) one small near
      exact ⟨n,.inr kind,path⟩
  obtain ⟨p,hp,pl,ps⟩ := mapped_path f rfl rfl path
  obtain ⟨q,hq,ql,qs⟩ := mapped_path g left.symm right.symm path
  have big : 1 < n := by rcases kind with h|(h|h|h) <;> omega
  have cyc := cycle_of_routes p q hp hq (by
    intro z zp zq
    obtain ⟨x,hx⟩ := ps z zp
    obtain ⟨y,hy⟩ := qs z zq
    rcases overlap x y (hx.trans hy.symm) with rfl|rfl
    · exact .inl hx.symm
    · exact .inr hx.symm) (by omega) (by omega)
  rw [pl,ql] at cyc
  rcases kind with rfl|kind
  · exact no (.inl cyc)
  · exact no (.inr (short_lifts kind cyc))

/-- Close two vertex-disjoint simple paths with one edge at each end. -/
theorem cycle_across_links {J : SimpleGraph W} {s t a b : W}
    (p : J.Walk s t) (q : J.Walk a b) (hp : p.IsPath) (hq : q.IsPath)
    (st : s ≠ t) (links : J.Adj s a) (linkt : J.Adj t b)
    (dis : p.support.Disjoint q.support) (length : 1 ≤ p.length) :
    cycleGraph (p.length + (q.length+2)) ⊑ J := by
  have awayS : s ∉ q.support := dis p.start_mem_support
  have awayT : t ∉ q.support := dis p.end_mem_support
  let walk := Walk.cons links (q.concat linkt.symm)
  have hw : walk.IsPath := (Walk.cons_isPath_iff ..).mpr
    ⟨hq.concat awayT linkt.symm,by simp [Walk.support_concat,awayS,st]⟩
  have wl : walk.length = q.length+2 := by simp [walk]
  rw [← wl]
  apply cycle_of_routes p walk hp hw ?_ (by omega) (by omega)
  intro z hpz hz
  simp only [walk,Walk.support_cons,Walk.support_concat,List.mem_cons,List.mem_append,
    List.not_mem_nil,or_false] at hz
  exact hz.elim Or.inl fun h => (h.resolve_left (dis hpz)) |> Or.inr

/-- The copies are disjoint and their corresponding marks are joined by edges.
A path one shorter than a dyadic length in each copy closes with these two links.
The equality of the two paths' lengths is supplied by the common source graph. -/
theorem copies_joined_at_marks [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (ab : a ≠ b) (da : 2 ≤ G.degree a) (db : 2 ≤ G.degree b)
    (normal : ∀ x, x ≠ a → x ≠ b → 3 ≤ G.degree x)
    {L : ℕ} (small : Fintype.card V ≤ L) (one : OneDefect.{u} L)
    (J : SimpleGraph W) (f g : G.Copy J) (left : J.Adj (f a) (g a)) (right : J.Adj (f b) (g b))
    (disjoint : ∀ x y, f x ≠ g y) :
    cycleGraph 4 ⊑ J ∨ cycleGraph 8 ⊑ J ∨ cycleGraph 16 ⊑ J ∨ cycleGraph 32 ⊑ J := by
  classical
  by_contra no
  obtain ⟨n,kind,path⟩ : ∃ n, (n = 1 ∨ Short (n+1)) ∧ PathLength G a b n := by
    by_cases adjacent : G.Adj a b
    · exact ⟨1,.inl rfl,adjacent.toWalk,by simp [adjacent.ne],by simp⟩
    · obtain ⟨p,hp,_,h⟩ := (Erdos64MarkedSaturation.marked_neighborhood G Short
        (fun J _ w => one V J w small) (seen f no) a b da db normal b ab).mp adjacent
      exact ⟨p.length,.inr h,p,hp,rfl⟩
  obtain ⟨p,hp,pl,ps⟩ := mapped_path f rfl rfl path
  obtain ⟨q,hq,ql,qs⟩ := mapped_path g rfl rfl path
  have pn : 0 < n := by rcases kind with h|(h|h|h) <;> omega
  have cyc := cycle_across_links p q hp hq (f.injective.ne ab) left right (by
    intro z zp zq
    obtain ⟨x,hx⟩ := ps z zp
    obtain ⟨y,hy⟩ := qs z zq
    exact disjoint x y (hx.trans hy.symm)) (by omega)
  rw [pl,ql] at cyc
  rcases kind with hn|hn
  · rw [hn] at cyc
    exact no (.inl cyc)
  · have h : n+(n+2) = (n+1)+(n+1) := by omega
    exact no (.inr (short_lifts hn (h ▸ cyc)))

/-- Four different two-terminal branches suffice. Their interior vertices are
pairwise disjoint. There are only three possible certified even path lengths,
so two branches supply the same length. -/
theorem four_distinct_branches (J : SimpleGraph W) {s t : W}
    (V : Fin 4 → Type u) [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    [∀ i, DecidableRel (G i).Adj] (a b : ∀ i, V i) (f : ∀ i, (G i).Copy J)
    (left : ∀ i, f i (a i) = s) (right : ∀ i, f i (b i) = t)
    (ab : ∀ i, a i ≠ b i) (nonedge : ∀ i, ¬(G i).Adj (a i) (b i))
    (da : ∀ i, (G i).degree (a i) = 2) (db : ∀ i, 2 ≤ (G i).degree (b i))
    (normal : ∀ i x, x ≠ a i → x ≠ b i → 3 ≤ (G i).degree x)
    (overlap : ∀ i j, i ≠ j → ∀ x y, f i x = f j y → f i x = s ∨ f i x = t)
    {L : ℕ} (small : ∀ i, Fintype.card (V i) ≤ L+1) (one : OneDefect.{u} L) :
    cycleGraph 4 ⊑ J ∨ cycleGraph 8 ⊑ J ∨ cycleGraph 16 ⊑ J ∨ cycleGraph 32 ⊑ J := by
  classical
  by_contra no
  have path (i : Fin 4) : ∃ n, Short n ∧ PathLength (G i) (a i) (b i) n := by
    have absent := seen (f i) no
    have res := Erdos64TerminalIdentification.short_terminal_path (G i) (b i) (a i) (ab i).symm
      (fun h => nonedge i h.symm) (db i) (da i) (fun x xb xa => normal i x xa xb)
      (by rintro (c|c|c)
          · exact absent 4 (.inl rfl) c
          · exact absent 8 (.inr (.inl rfl)) c
          · exact absent 16 (.inr (.inr rfl)) c)
      L (small i) (by
        intro Y _ H _ w size low reg
        obtain ⟨m,_,kind,c⟩ := one Y H w size low reg
        rcases kind with rfl|rfl|rfl
        · exact .inl c
        · exact .inr (.inl c)
        · exact .inr (.inr c))
    have flip {n} (p : PathLength (G i) (b i) (a i) n) : PathLength (G i) (a i) (b i) n := by
      obtain ⟨w,hw,len⟩ := p
      exact ⟨w.reverse,hw.reverse,by simpa using len⟩
    rcases res with c|c|c
    · exact ⟨4,.inl rfl,flip c⟩
    · exact ⟨8,.inr (.inl rfl),flip c⟩
    · exact ⟨16,.inr (.inr rfl),flip c⟩
  choose n kind route using path
  let bucket (i : Fin 4) : Fin 3 := if n i = 4 then 0 else if n i = 8 then 1 else 2
  obtain ⟨i,j,ne,eqBucket⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket (by decide)
  have eqn : n i = n j := by
    rcases kind i with hi|hi|hi <;> rcases kind j with hj|hj|hj <;> simp_all [bucket]
  obtain ⟨p,hp,pl,ps⟩ := mapped_path (f i) (left i) (right i) (route i)
  obtain ⟨q,hq,ql,qs⟩ := mapped_path (f j) (left j) (right j) (route j)
  have big : 1 < n i := by rcases kind i with h|h|h <;> omega
  have cyc := cycle_of_routes p q hp hq (by
    intro z zp zq
    obtain ⟨x,hx⟩ := ps z zp
    obtain ⟨y,hy⟩ := qs z zq
    exact hx ▸ overlap i j ne x y (hx.trans hy.symm)) (by omega) (by omega)
  rw [pl,ql,← eqn] at cyc
  exact no (.inr (short_lifts (kind i) cyc))

end Erdos64ParallelTerminals
