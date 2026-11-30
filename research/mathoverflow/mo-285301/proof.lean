import OMAStatements.S_mo_285301

namespace OMA.S_mo_285301
open Finset
variable {n t : ℕ} {G : Fin n → Finset (Fin n)}

private def link {t} : Cell t → Cell t → Prop
  | .left _, .right _ | .left _, .rightTip | .right _, .left _ | .right _, .leftTip
  | .leftTip, .right _ | .leftTip, .socket | .rightTip, .left _ | .rightTip, .socket
  | .socket, .leftTip | .socket, .rightTip => True
  | _, _ => False

private theorem mem_inside (x y : Cell t) : y ∈ inside t x ↔ link x y := by
  cases x <;> cases y <;> simp [inside,link]

private theorem link_irrefl (x : Cell t) : ¬link x x := by cases x <;> simp [link]
private theorem link_symm (x y : Cell t) : link x y ↔ link y x := by
  cases x <;> cases y <;> simp [link]
private theorem link_triangle (x y z : Cell t) : link x y → link x z → ¬link y z := by
  cases x <;> cases y <;> cases z <;> simp [link]

private def rel (t : ℕ) (G : Fin n → Finset (Fin n)) : Output t G → Output t G → Prop
  | .inl (i,v), .inl (j,u) => i=j ∧ u ∈ G v
  | .inl (_,v), .inr (h,c) | .inr (h,c), .inl (_,v) => h.1=v ∧ c=.socket
  | .inr (h,c), .inr (k,b) => h=k ∧ link c b

private theorem nbr (x y : Output t G) : y ∈ neighbors t G x ↔ rel t G x y := by
  rcases x with ⟨i,v⟩|⟨h,c⟩ <;> rcases y with ⟨j,u⟩|⟨k,b⟩
  · simp [neighbors,rel,Finset.mem_image,and_comm]
  · rcases k with ⟨w,l⟩
    simp only [neighbors,rel,Finset.inr_mem_disjSum,Finset.mem_image,Finset.mem_univ,
      true_and,Prod.mk.injEq]
    constructor
    · rintro ⟨j,h,hb⟩
      exact ⟨(congrArg Sigma.fst h).symm,hb.symm⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨l,rfl,rfl⟩
  · by_cases hc : c = .socket <;> simp [neighbors,rel,hc,Finset.mem_image,eq_comm]
  · simp [neighbors,rel,Finset.mem_image,mem_inside,and_comm]

private theorem simple_out (hg : SimpleTriangleFree G) : SimpleTriangleFree (neighbors t G) := by
  obtain ⟨irr,sym,tri⟩ := hg
  refine ⟨?_,?_,?_⟩
  · rintro (⟨i,v⟩ | ⟨h,c⟩) <;> simp [nbr,rel,irr,link_irrefl]
  · rintro (⟨i,v⟩ | ⟨h,c⟩) (⟨j,u⟩ | ⟨k,b⟩) <;> simp only [nbr,rel]
    all_goals first | tauto | grind [link_symm]
  · rintro (⟨i,v⟩ | ⟨h,c⟩) (⟨j,u⟩ | ⟨k,b⟩) hxy (⟨l,w⟩ | ⟨m,e⟩) hxz hyz
    all_goals simp only [nbr,rel] at *
    all_goals grind [link_irrefl,link_triangle]

private theorem degree_out (hg : ∀ v, (G v).card ≤ 3) (x : Output t G) :
    (neighbors t G x).card=t+3 := by
  rcases x with ⟨i,v⟩|⟨h,c⟩
  · have hi : Function.Injective (fun j : Fin (t+3 - (G v).card) =>
        ((⟨v,j⟩ : Hole t G), (Cell.socket : Cell t))) := by intro _ _ e; simpa using e
    simp [neighbors,Finset.card_image_of_injective _ hi,
      Finset.card_image_of_injective _ (Prod.mk_right_injective i)]
    have := hg v
    omega
  · have il : Function.Injective (@Cell.left t) := by intro _ _ e; simpa using e
    have ir : Function.Injective (@Cell.right t) := by intro _ _ e; simpa using e
    have ii : Function.Injective (fun i : Fin (t+1) => (i,h.1)) := by intro _ _ e; simpa using e
    cases c <;> simp [neighbors,inside,Finset.card_image_of_injective _ il,
      Finset.card_image_of_injective _ ir,Finset.card_image_of_injective _ ii,
      Finset.card_image_of_injective _ (Prod.mk_right_injective h)]


private def leftRow (t : ℕ) : Finset (Cell t) := univ.image Cell.left
private def rightRow (t : ℕ) : Finset (Cell t) := univ.image Cell.right
private def fullLeft (t : ℕ) : Finset (Cell t) := insert .leftTip (leftRow t)

private theorem left_size : (leftRow t).card=t+2 := by
  have h : Function.Injective (@Cell.left t) := by intro _ _ e; simpa using e
  simp [leftRow,Finset.card_image_of_injective _ h]
private theorem right_size : (rightRow t).card=t+2 := by
  have h : Function.Injective (@Cell.right t) := by intro _ _ e; simpa using e
  simp [rightRow,Finset.card_image_of_injective _ h]
private theorem full_size : (fullLeft t).card=t+3 := by
  simp [fullLeft,Finset.card_insert_of_notMem (show Cell.leftTip ∉ leftRow t by simp [leftRow]),left_size]

private theorem full_indep : Independent (inside t) (fullLeft t) := by
  intro x hx y hy; cases x <;> cases y <;> simp_all [fullLeft,leftRow,mem_inside,link]

private theorem local_cap (s : Finset (Cell t)) (hs : Independent (inside t) s) : s.card ≤ t+3 := by
  have ban (x y : Cell t) (h : link x y) (hx : x ∈ s) : y ∉ s :=
    fun hy => hs x hx y hy ((mem_inside x y).2 h)
  by_cases l : ∃ i, Cell.left i ∈ s
  · obtain ⟨i,hi⟩ := l
    have nr (j) := ban (.left i) (.right j) (by trivial) hi
    have nt := ban (.left i) .rightTip (by trivial) hi
    by_cases hup : Cell.leftTip ∈ s
    · have ns := ban .leftTip .socket (by trivial) hup
      have sub : s ⊆ fullLeft t := by
        intro x hx; cases x <;> simp_all [fullLeft,leftRow]
      exact (card_le_card sub).trans_eq full_size
    · have sub : s ⊆ insert .socket (leftRow t) := by
        intro x hx; cases x <;> simp_all [leftRow]
      exact (card_le_card sub).trans ((card_insert_le ..).trans (by have := left_size (t:=t); omega))
  · have nl (i) : Cell.left i ∉ s := fun h => l ⟨i,h⟩
    by_cases r : ∃ i, Cell.right i ∈ s
    · obtain ⟨i,hi⟩ := r
      have nt := ban (.right i) .leftTip (by trivial) hi
      by_cases hv : Cell.rightTip ∈ s
      · have ns := ban .rightTip .socket (by trivial) hv
        have sub : s ⊆ insert .rightTip (rightRow t) := by
          intro x hx; cases x <;> simp_all [rightRow]
        exact (card_le_card sub).trans ((card_insert_le ..).trans (by have := right_size (t:=t); omega))
      · have sub : s ⊆ insert .socket (rightRow t) := by
          intro x hx; cases x <;> simp_all [rightRow]
        exact (card_le_card sub).trans ((card_insert_le ..).trans (by have := right_size (t:=t); omega))
    · have nr (i) : Cell.right i ∉ s := fun h => r ⟨i,h⟩
      have sub : s ⊆ ({.leftTip,.rightTip,.socket} : Finset (Cell t)) := by
        intro x hx; cases x <;> simp_all
      exact (card_le_card sub).trans (by simp)

private def slice {A B : Type} [Fintype B] [DecidableEq A] [DecidableEq B]
    (s : Finset (A × B)) (a : A) : Finset B := univ.filter (fun b => (a,b) ∈ s)

private theorem slice_card {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (s : Finset (A × B)) : s.card = ∑ a, (slice s a).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro i _
  have e : ((slice s i).image (Prod.mk i)) = s.filter (fun p => p.1=i) := by
    ext ⟨j,b⟩; simp [slice, and_comm]; grind
  rw [← e,card_image_of_injective _ (Prod.mk_right_injective i)]

private theorem out_upper {a : ℕ} (base : ∀ s, Independent G s → s.card ≤ a)
    (s : Finset (Output t G)) (hs : Independent (neighbors t G) s) :
    s.card ≤ (t+1)*a + Fintype.card (Hole t G)*(t+3) := by
  have hL (i : Fin (t+1)) : (slice s.toLeft i).card ≤ a := by
    apply base
    intro x hx y hy he
    have hx' : Sum.inl (i,x) ∈ s := by simpa [slice] using hx
    have hy' : Sum.inl (i,y) ∈ s := by simpa [slice] using hy
    exact hs _ hx' _ hy' ((nbr _ _).2 ⟨rfl,he⟩)
  have hR (h : Hole t G) : (slice s.toRight h).card ≤ t+3 := by
    apply local_cap
    intro x hx y hy he
    have hx' : Sum.inr (h,x) ∈ s := by simpa [slice] using hx
    have hy' : Sum.inr (h,y) ∈ s := by simpa [slice] using hy
    exact hs _ hx' _ hy' ((nbr _ _).2 ⟨rfl,(mem_inside _ _).1 he⟩)
  rw [← card_toLeft_add_card_toRight,slice_card s.toLeft,slice_card s.toRight]
  exact Nat.add_le_add (by simpa using Finset.sum_le_sum (s:=univ) (fun i _ => hL i))
    (by simpa using Finset.sum_le_sum (s:=univ) (fun h _ => hR h))

private theorem out_lower {a : ℕ} (s : Finset (Fin n)) (hs : Independent G s) (ha : s.card=a) :
    ∃ u : Finset (Output t G), Independent (neighbors t G) u ∧
      u.card=(t+1)*a+Fintype.card (Hole t G)*(t+3) := by
  let u : Finset (Output t G) :=
    (univ ×ˢ s).disjSum (univ ×ˢ fullLeft t)
  refine ⟨u,?_,?_⟩
  · rintro (⟨i,v⟩|⟨h,c⟩) hx (⟨j,w⟩|⟨k,b⟩) hy he
    all_goals simp only [u,Finset.inl_mem_disjSum,Finset.inr_mem_disjSum,
      mem_product,mem_univ,true_and,nbr,rel] at *
    · exact hs v hx w hy he.2
    · have hb := he.2; subst b; simp [fullLeft,leftRow] at hy
    · have hc := he.2; subst c; simp [fullLeft,leftRow] at hx
    · exact full_indep c hx b hy ((mem_inside _ _).2 he.2)
  · simp [u,ha,full_size]

private def cellEquiv (t : ℕ) : Cell t ≃ (Fin (t+2) ⊕ (Fin (t+2) ⊕ Fin 3)) where
  toFun
    | .left i => .inl i
    | .right i => .inr (.inl i)
    | .leftTip => .inr (.inr 0)
    | .rightTip => .inr (.inr 1)
    | .socket => .inr (.inr 2)
  invFun
    | .inl i => .left i
    | .inr (.inl i) => .right i
    | .inr (.inr i) => ![Cell.leftTip, Cell.rightTip, Cell.socket] i
  left_inv c := by cases c <;> rfl
  right_inv c := by rcases c with i | (i|i); rfl; rfl; fin_cases i <;> rfl

private theorem correct : type_of% @main := by
  intro n t a G hg hdeg hα
  obtain ⟨⟨s,hs,ha⟩,hu⟩ := hα
  refine ⟨simple_out hg,degree_out hdeg,?_,out_lower s hs ha,fun u hi => out_upper hu u hi⟩
  have hcell : Fintype.card (Cell t) = 2*(t+3)+1 := by
    rw [Fintype.card_congr (cellEquiv t)]; simp; omega
  simp [Output,hcell]

end OMA.S_mo_285301

theorem OMA.solution : type_of% @OMA.S_mo_285301.main := OMA.S_mo_285301.correct

