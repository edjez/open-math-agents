import Erdos64DistantSeparator

/-! Joining two marks to one fresh vertex forces a terminal path two edges
shorter than an allowed cycle. -/
namespace Erdos64TerminalProbe
open SimpleGraph Finset Erdos64TerminalSpectrum Erdos64MarkedEndpoints Erdos64DistantSeparator
open scoped Classical
universe u
variable {V : Type u}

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

set_option maxHeartbeats 600000 in
/-- A fresh degree-two vertex supplies a two-edge path between the marked
vertices. All original degree defects are repaired. -/
theorem two_edge_probe [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V)
    (st : s ≠ t) (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (normal : ∀ y, y ≠ s → y ≠ t → 3 ≤ G.degree y)
    {L : ℕ} (one : OneDefect.{u} L) (size : Fintype.card V + 1 ≤ L) (bad : ¬ Found G) :
    ∃ n, Short (n+2) ∧ PathLength G s t n := by
  classical
  let f : V ↪ Option V := ⟨some,Option.some_injective _⟩
  let r (x : Option V) := x.getD s
  have left : Function.LeftInverse r f := fun _ => rfl
  let H := G.map f
  let T : SimpleGraph (Option V) := edge (f s) none ⊔ edge none (f t)
  let J := H ⊔ T
  let : DecidableRel J.Adj := Classical.decRel _
  have hsn : T.Adj (f s) none := Or.inl ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,by simp [f]⟩)
  have hnt : T.Adj none (f t) := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,by simp [f]⟩)
  have fresh (x : V) : none ∉ (G.neighborFinset x).map f := by simp [f]
  have embed (x : V) : (G.neighborFinset x).map f ⊆ J.neighborFinset (f x) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    exact (J.mem_neighborFinset ..).mpr (Or.inl (map_adj_apply.mpr ((G.mem_neighborFinset ..).mp hz)))
  have boosted (x : V) (adj : T.Adj (f x) none) : G.degree x + 1 ≤ J.degree (f x) := by
    have subset : insert none ((G.neighborFinset x).map f) ⊆ J.neighborFinset (f x) :=
      insert_subset ((J.mem_neighborFinset ..).mpr (Or.inr adj)) (embed x)
    have cnt := card_le_card subset
    rwa [card_insert_of_notMem (fresh x),card_map] at cnt
  have mark : 2 ≤ J.degree none := by
    have subset : ({f s,f t} : Finset (Option V)) ⊆ J.neighborFinset none := by
      intro z hz
      rcases (show z = f s ∨ z = f t by simpa using hz) with rfl|rfl
      · exact (J.mem_neighborFinset ..).mpr (Or.inr hsn.symm)
      · exact (J.mem_neighborFinset ..).mpr (Or.inr hnt)
    have cnt := card_le_card subset
    rwa [card_pair (f.injective.ne st)] at cnt
  have min3 (x : Option V) (ne : x ≠ none) : 3 ≤ J.degree x := by
    obtain ⟨v,rfl⟩ := Option.ne_none_iff_exists'.mp ne
    change 3 ≤ J.degree (f v)
    by_cases vs : v = s
    · subst v; exact (Nat.succ_le_succ ds).trans (boosted s hsn)
    by_cases vt : v = t
    · subst v; exact (Nat.succ_le_succ dt).trans (boosted t hnt.symm)
    · have cnt := card_le_card (embed v)
      rw [card_map] at cnt
      exact (normal v vs vt).trans cnt
  obtain ⟨m,hm,good,cyc⟩ := one (Option V) J none (by simpa using size) mark min3
  have tree : T.IsAcyclic := (isAcyclic_starGraph (none : Option V)).anti (by
    intro x y xy
    have ne := xy.ne
    apply starGraph_adj.mpr ⟨ne,?_⟩
    rcases xy with h|h
    · exact ((edge_adj ..).mp h).1.elim (fun e => .inr e.2) (fun e => .inl e.1)
    · exact ((edge_adj ..).mp h).1.elim (fun e => .inl e.1) (fun e => .inr e.2))
  have only (x : Option V) (xs : x ≠ f s) (xt : x ≠ f t) :
      (∀ y, ¬H.Adj x y) ∨ (∀ y, ¬T.Adj x y) := by
    cases x with
    | none =>
      left
      rintro y ⟨_,v,_,_,hv,_⟩
      exact Option.some_ne_none v hv
    | some v =>
      right
      rintro y (h|h)
      · rcases ((edge_adj ..).mp h).1 with e|e
        · exact xs e.1
        · exact Option.some_ne_none v e.1
      · rcases ((edge_adj ..).mp h).1 with e|e
        · exact Option.some_ne_none v e.1
        · exact xt e.1
  obtain ⟨n,k,p,⟨q,hq,qk⟩,sum⟩ := path_sum_of_two_terminal_union H T (f.injective.ne st) only hm
    (no_new_cycle_in_image G f r left hm (fun c => bad ⟨m,good,c⟩))
    (fun c => by obtain ⟨_,w,hw,_⟩ := (cycleGraph_isContained_iff hm).mp c; exact tree w hw) cyc
  let via := Walk.cons hsn hnt.toWalk
  have shortest : via.IsPath := by
    simp [via,Walk.cons_isPath_iff,f,st]
  let : Subsingleton (T.Path (f s) (f t)) := isAcyclic_iff_subsingleton_path.mp tree _ _
  have eqn := Subsingleton.elim (⟨q,hq⟩ : T.Path _ _) ⟨via,shortest⟩
  have same : q = via := congrArg Subtype.val eqn
  have two : k = 2 := by rw [← qk,same]; rfl
  exact ⟨n,(show n+2=m by omega) ▸ good,path_in_image G f r left p⟩

/-- Once the ports are seven apart, the only possible path offered by the probe
has length fourteen. -/
theorem port_path_14 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (st : s ≠ t) (far : ∀ p : G.Walk s t, 7 ≤ p.length)
    (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (normal : ∀ y, y ≠ s → y ≠ t → 3 ≤ G.degree y)
    {L : ℕ} (one : OneDefect.{u} L) (size : Fintype.card V + 1 ≤ L) (bad : ¬Found G) :
    PathLength G s t 14 := by
  obtain ⟨n,good,p,hp,len⟩ := two_edge_probe G s t st ds dt normal one size bad
  have bound := far p
  exact ⟨p,hp,by rcases good with h|h|h <;> omega⟩

/-- A two-attachment gadget whose minimum transit length is three or seven
has another transit of at least twice that length. Length counts internal
edges, and the conclusion also holds when the minimum is only bounded below. -/
theorem transit_spread [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (st : s ≠ t) (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (normal : ∀ y, y ≠ s → y ≠ t → 3 ≤ G.degree y)
    {L d : ℕ} (one : OneDefect.{u} L) (size : Fintype.card V + 1 ≤ L)
    (bad : ¬Found G) (minimum : d = 3 ∨ d = 7) (far : ∀ p : G.Walk s t, d ≤ p.length) :
    ∃ n, 2*d ≤ n ∧ PathLength G s t n := by
  obtain ⟨n,kind,p,hp,len⟩ := two_edge_probe G s t st ds dt normal one size bad
  refine ⟨n,?_,p,hp,len⟩
  have bound := far p
  rcases kind with h|h|h <;> rcases minimum with rfl|rfl <;> omega

private theorem edge_cut_by_orders {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V]
    (J : SimpleGraph V) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (a b : V₁) (c d : V₂)
    (ab : a ≠ b) (cd : c ≠ d) (ds₁ : 2 ≤ G₁.degree a) (dt₁ : 2 ≤ G₁.degree b)
    (ds₂ : 2 ≤ G₂.degree c) (dt₂ : 2 ≤ G₂.degree d)
    (ord₁ : ∀ y, y ≠ a → y ≠ b → 3 ≤ G₁.degree y) (ord₂ : ∀ y, y ≠ c → y ≠ d → 3 ≤ G₂.degree y)
    (far₁ : ∀ p : G₁.Walk a b, 9 ≤ p.length) (far₂ : ∀ p : G₂.Walk c d, 9 ≤ p.length)
    (f : G₁.Copy J) (g : G₂.Copy J) (dis : ∀ x y, f x ≠ g y)
    (link₁ : J.Adj (f a) (g c)) (link₂ : J.Adj (f b) (g d))
    {K L : ℕ} (two : Erdos64SeparatorOrders.Checked (@Found.{u}) K 2) (one : OneDefect.{u} L)
    (orders : K < Fintype.card V₁ → K < Fintype.card V₂ →
      Fintype.card V₁ + Fintype.card V₂ ≤ Fintype.card V →
      Fintype.card V₁ ≤ L+1 ∧ Fintype.card V₂ ≤ L+1 ∧
      (L < Fintype.card V₁ → Fintype.card V₂ + 1 ≤ L) ∧
      (L < Fintype.card V₂ → Fintype.card V₁ + 1 ≤ L))
    (bad : ¬Found J) : cycleGraph 32 ⊑ J := by
  classical
  have found_mono' {X : Type u} {H : SimpleGraph X} (incl : H ⊑ J) (h : Found H) : Found J := by
    obtain ⟨m,good,c⟩ := h
    exact ⟨m,good,c.trans incl⟩
  have low {X : Type u} [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (u v : X)
      (du : 2 ≤ H.degree u) (dv : 2 ≤ H.degree v) (normal : ∀ y, y ≠ u → y ≠ v → 3 ≤ H.degree y)
      (copy : H.Copy J) : K < Fintype.card X := by
    by_contra! small
    apply bad (found_mono' ⟨copy⟩ (two X H {u,v} (by have := H.degree_lt_card_verts u; omega) small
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
  obtain ⟨up₁,up₂,small₂,small₁⟩ := orders lo₁ lo₂ total
  have absent₁ : ¬Found G₁ := fun h => bad (found_mono' ⟨f⟩ h)
  have absent₂ : ¬Found G₂ := fun h => bad (found_mono' ⟨g⟩ h)
  have join {n k : ℕ} (h₁ : PathLength G₁ a b n) (h₂ : PathLength G₂ c d k)
      (positive : 1 ≤ n) (sum : n+(k+2)=32) : cycleGraph 32 ⊑ J := by
    obtain ⟨p,hp,lp,ps⟩ := Erdos64ParallelTerminals.mapped_path f rfl rfl h₁
    obtain ⟨q,hq,lq,qs⟩ := Erdos64ParallelTerminals.mapped_path g rfl rfl h₂
    have cyc := Erdos64ParallelTerminals.cycle_across_links p q hp hq (f.injective.ne ab) link₁ link₂
      (by intro z zp zq
          obtain ⟨x,hx⟩ := ps z zp
          obtain ⟨y,hy⟩ := qs z zq
          exact dis x y (hx.trans hy.symm)) (by omega)
    rw [lp,lq] at cyc
    exact sum ▸ cyc
  by_cases first : Fintype.card V₁ ≤ L
  · by_cases second : Fintype.card V₂ ≤ L
    · apply join (port_path_15 G₁ a b ab (fun p => (by have := far₁ p; omega))
        ds₁ dt₁ ord₁ absent₁ one first) (port_path_15 G₂ c d cd
          (fun p => (by have := far₂ p; omega)) ds₂ dt₂ ord₂ absent₂ one second) <;> decide
    · apply join (port_path_14 G₁ a b ab (fun p => (by have := far₁ p; omega))
        ds₁ dt₁ ord₁ one (by omega) absent₁) (port_path_16 G₂ c d cd far₂
          (by omega) ord₂ absent₂ one (by omega)) <;> decide
  · apply join (port_path_16 G₁ a b ab far₁ (by omega) ord₁ absent₁ one (by omega))
      (port_path_14 G₂ c d cd (fun p => (by have := far₂ p; omega))
        ds₂ dt₂ ord₂ one (by omega) absent₂) <;> decide

/-- At distance nine in each side, the split with one additional vertex
has a sixteen-edge path on the larger side and a fourteen-edge path on
the smaller side. -/
theorem edge_cut_farther {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V]
    (J : SimpleGraph V) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (a b : V₁) (c d : V₂)
    (ab : a ≠ b) (cd : c ≠ d) (ds₁ : 2 ≤ G₁.degree a) (dt₁ : 2 ≤ G₁.degree b)
    (ds₂ : 2 ≤ G₂.degree c) (dt₂ : 2 ≤ G₂.degree d)
    (ord₁ : ∀ y, y ≠ a → y ≠ b → 3 ≤ G₁.degree y) (ord₂ : ∀ y, y ≠ c → y ≠ d → 3 ≤ G₂.degree y)
    (far₁ : ∀ p : G₁.Walk a b, 9 ≤ p.length) (far₂ : ∀ p : G₂.Walk c d, 9 ≤ p.length)
    (f : G₁.Copy J) (g : G₂.Copy J) (dis : ∀ x y, f x ≠ g y)
    (link₁ : J.Adj (f a) (g c)) (link₂ : J.Adj (f b) (g d))
    {K L : ℕ} (two : Erdos64SeparatorOrders.Checked (@Found.{u}) K 2) (one : OneDefect.{u} L)
    (gap : K+2 ≤ L) (size : Fintype.card V ≤ K+L+2) (bad : ¬Found J) : cycleGraph 32 ⊑ J := by
  apply edge_cut_by_orders J G₁ G₂ a b c d ab cd ds₁ dt₁ ds₂ dt₂ ord₁ ord₂ far₁ far₂ f g dis link₁ link₂ two one ?_ bad
  omega

private theorem even_side [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V)
    (ab : a ≠ b) (da : G.degree a = 2) (db : G.degree b = 2)
    (ord : ∀ x, x ≠ a → x ≠ b → G.degree x = 3) : Fintype.card V % 2 = 0 := by
  classical
  have atVertex (x : V) : G.degree x + (if x=a then 1 else 0) + (if x=b then 1 else 0) = 3 := by
    by_cases ha : x = a
    · subst x; simp [da,ab]
    by_cases hb : x = b
    · subst x; simp [db,ab.symm]
    · simp [ha,hb,ord x ha hb]
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => atVertex x)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,smul_eq_mul] at total
  rw [G.sum_degrees_eq_twice_card_edges] at total
  omega

/-- For pieces obtained by removing two independent edges from a cubic host,
each side has even order. This includes the additional split of 38 and 32. -/
theorem cubic_edge_cut_70 {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V]
    (J : SimpleGraph V) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (a b : V₁) (c d : V₂)
    (ab : a ≠ b) (cd : c ≠ d) (ds₁ : G₁.degree a = 2) (dt₁ : G₁.degree b = 2)
    (ds₂ : G₂.degree c = 2) (dt₂ : G₂.degree d = 2)
    (ord₁ : ∀ y, y ≠ a → y ≠ b → G₁.degree y = 3) (ord₂ : ∀ y, y ≠ c → y ≠ d → G₂.degree y = 3)
    (far₁ : ∀ p : G₁.Walk a b, 9 ≤ p.length) (far₂ : ∀ p : G₂.Walk c d, 9 ≤ p.length)
    (f : G₁.Copy J) (g : G₂.Copy J) (dis : ∀ x y, f x ≠ g y)
    (link₁ : J.Adj (f a) (g c)) (link₂ : J.Adj (f b) (g d))
    (two : Erdos64SeparatorOrders.Checked (@Found.{u}) 30 2) (one : OneDefect.{u} 37)
    (size : Fintype.card V ≤ 70) (bad : ¬Found J) : cycleGraph 32 ⊑ J := by
  have even₁ := even_side G₁ a b ab ds₁ dt₁ ord₁
  have even₂ := even_side G₂ c d cd ds₂ dt₂ ord₂
  apply edge_cut_by_orders J G₁ G₂ a b c d ab cd ds₁.ge dt₁.ge ds₂.ge dt₂.ge
    (fun y ha hb => (ord₁ y ha hb).ge) (fun y hc hd => (ord₂ y hc hd).ge)
    far₁ far₂ f g dis link₁ link₂ two one ?_ bad
  omega

end Erdos64TerminalProbe
