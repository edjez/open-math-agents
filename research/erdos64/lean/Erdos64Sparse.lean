import Mathlib

/-! Local certificates for C4/C8-free two-degenerate graphs. -/

namespace Erdos64Sparse

open Finset SimpleGraph
open scoped Classical

abbrev Edges := List (ℕ × ℕ)

/-- A row is the preceding neighborhood of the new label. The route lists a
cycle when no successor is specified, or embeds the successor representative. -/
structure Step where
  row : List ℕ
  next : Option ℕ
  route : List ℕ
  deriving Repr

structure Pattern where
  edges : Edges
  steps : List Step
  deriving Repr

def linked (es : Edges) (x y : ℕ) : Bool := es.contains (x,y) || es.contains (y,x)

def extend (es : Edges) (n : ℕ) (row : List ℕ) : Edges := es ++ row.map (fun x => (x,n))

def options (n : ℕ) : List (List ℕ) :=
  (List.range 3).flatMap (fun k => (List.range n).sublistsLen k)

def checkStep (n : ℕ) (es : Edges) (later : List Pattern) (s : Step) : Bool :=
  let more := extend es n s.row
  let p := s.route
  decide p.Nodup && p.all (· < n+1) &&
    match s.next with
    | none =>
      (p.length == 4 || p.length == 8) &&
      (List.range p.length).all (fun i => linked more p[i]! p[(i+1) % p.length]!)
    | some j =>
      match later[j]? with
      | none => false
      | some q =>
        p.length == n+1 && q.edges.length == more.length &&
        q.edges.all (fun e => decide (e.1 < p.length ∧ e.2 < p.length) &&
          linked more p[e.1]! p[e.2]!)

/-- Check every row of size at most two that preserves the density threshold. -/
def checkLevelAt (deficit n : ℕ) (current later : List Pattern) : Bool :=
  current.all fun p => (options n).all fun row =>
    decide (2*(n+1) > p.edges.length + row.length + deficit) ||
      p.steps.any (fun s => s.row == row && checkStep n p.edges later s)

abbrev checkLevel := checkLevelAt 5

/-- The representative's edges occur among n distinct ambient vertices. -/
def Valid {V : Type} (G : SimpleGraph V) (n : ℕ) (es : Edges) (f : ℕ → V) : Prop :=
  (∀ i < n, ∀ j < n, f i = f j → i = j) ∧
  ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ G.Adj (f e.1) (f e.2)

def Ring {V : Type} (G : SimpleGraph V) := cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G

private theorem edge_of_linked {V : Type} {G : SimpleGraph V} {n : ℕ} {es : Edges}
    {f : ℕ → V} (ok : Valid G n es f) {x y : ℕ} (h : linked es x y = true) :
    G.Adj (f x) (f y) := by
  simp only [linked, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact (ok.2 _ h).2.2
  · exact (ok.2 _ h).2.2.symm

private theorem ring_of_labels {V : Type} {G : SimpleGraph V} {n : ℕ} {es : Edges}
    {f : ℕ → V} (ok : Valid G n es f) (p : List ℕ) (distinct : p.Nodup)
    (bounds : ∀ x ∈ p, x < n) (size : p.length = 4 ∨ p.length = 8)
    (edges : ∀ i < p.length, linked es p[i]! p[(i+1)%p.length]! = true) : Ring G := by
  have large : 3 ≤ p.length := by omega
  have pos : 0 < p.length := by omega
  let route (i : Fin p.length) := f (p.get i)
  have inj : Function.Injective route := by
    intro i j eq
    apply (List.nodup_iff_injective_get.mp distinct)
    exact ok.1 _ (bounds _ (List.get_mem ..)) _ (bounds _ (List.get_mem ..)) eq
  let : NeZero p.length := ⟨by omega⟩
  have step (i : Fin p.length) : G.Adj (route i) (route (i+1)) := by
    have idx : (i+1 : Fin p.length).val = (i.val+1) % p.length := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < p.length)]
    have h := edge_of_linked ok (edges i.val i.isLt)
    have hn := Nat.mod_lt (i.val+1) pos
    simpa only [route,List.get_eq_getElem,idx,getElem!_pos,i.isLt,hn] using h
  have sub : cycleGraph p.length ⊑ G := by
    refine ⟨⟨⟨route,?_⟩,inj⟩⟩
    intro i j hij
    have h : i-j=1 ∨ j-i=1 := by
      simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < p.length)] using cycleGraph_adj'.mp hij
    rcases h with h | h
    · have e : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa [e] using (step j).symm
    · have e : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa [e] using step i
  rcases size with h | h
  · exact Or.inl (h ▸ sub)
  · exact Or.inr (h ▸ sub)

/-- Keep the exact edge count alongside a spanning representative. -/
def Classified {V : Type} (G : SimpleGraph V) (n e : ℕ) (level : List Pattern) : Prop :=
  ∃ p ∈ level, p.edges.length = e ∧ ∃ f, Valid G n p.edges f

theorem step_sound {V : Type} {G : SimpleGraph V} {n : ℕ} {es : Edges} {later : List Pattern}
    {s : Step} (yes : checkStep n es later s = true) {f : ℕ → V}
    (real : Valid G (n+1) (extend es n s.row) f) :
    Ring G ∨ Classified G (n+1) (es.length+s.row.length) later := by
  unfold checkStep at yes
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at yes
  obtain ⟨⟨distinct,bounds⟩, test⟩ := yes
  cases which : s.next with
  | none =>
    simp only [which, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at test
    exact Or.inl (ring_of_labels real s.route distinct (by simpa using bounds) test.1 test.2)
  | some j =>
    cases atJ : later[j]? with
    | none => simp [which,atJ] at test
    | some q =>
      simp only [which, atJ, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at test
      obtain ⟨⟨size,number⟩,edges⟩ := test
      refine Or.inr ⟨q, List.mem_of_getElem? atJ, by simpa [extend] using number, fun i => f s.route[i]!, ?_, ?_⟩
      · intro i hi j hj eq
        have hi' : i < s.route.length := by omega
        have hj' : j < s.route.length := by omega
        have mi : s.route[i]! ∈ s.route := by simp only [getElem!_pos s.route i hi']; exact List.getElem_mem ..
        have mj : s.route[j]! ∈ s.route := by simp only [getElem!_pos s.route j hj']; exact List.getElem_mem ..
        have same := real.1 _ (by simpa using bounds _ mi) _ (by simpa using bounds _ mj) eq
        apply congrArg Fin.val ((List.nodup_iff_injective_get.mp distinct) (a₁ := ⟨i,hi'⟩) (a₂ := ⟨j,hj'⟩) ?_)
        simpa only [getElem!_pos s.route i hi',getElem!_pos s.route j hj',List.get_eq_getElem] using same
      · intro e he
        obtain ⟨⟨hi,hj⟩,edge⟩ := edges e he
        exact ⟨by omega,by omega,edge_of_linked real edge⟩

theorem level_sound {V : Type} {G : SimpleGraph V} {deficit n : ℕ} {current later : List Pattern}
    (check : checkLevelAt deficit n current later = true) {p : Pattern} (mem : p ∈ current)
    (row : List ℕ) (selected : row ∈ options n) (dense : 2*(n+1) ≤ p.edges.length+row.length+deficit)
    {f : ℕ → V} (valid : Valid G (n+1) (extend p.edges n row) f) :
    Ring G ∨ Classified G (n+1) (p.edges.length+row.length) later := by
  have atRow := List.all_eq_true.mp (List.all_eq_true.mp check p mem) row selected
  simp only [Bool.or_eq_true, decide_eq_true_eq,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at atRow
  obtain ⟨s, _,same,ok⟩ := atRow.resolve_left (by omega)
  subst row
  exact step_sound ok valid

/-- Restore a vertex of degree at most two to a spanning representative. -/
theorem restore_vertex {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (n : ℕ) (card : Fintype.card ↥(({v} : Set V)ᶜ) = n) (low : G.degree v ≤ 2)
    (es : Edges) {f : ℕ → ↥(({v} : Set V)ᶜ)} (valid : Valid (G.induce _) n es f) :
    ∃ row ∈ options n, row.length = G.degree v ∧ ∃ g, Valid G (n+1) (extend es n row) g := by
  classical
  have away (i : ℕ) : (f i).val ≠ v := by exact (f i).prop
  let e (i : Fin n) := f i.val
  have onto : Function.Surjective e := ((Fintype.bijective_iff_injective_and_card e).mpr
    ⟨fun i j eq => Fin.ext (valid.1 i.val i.isLt j.val j.isLt eq), by simpa using card.symm⟩).2
  let row := (List.range n).filter fun i => G.Adj (f i).val v
  have row_mem (i) : i ∈ row ↔ i < n ∧ G.Adj (f i).val v := by simp [row]
  have size : row.length = G.degree v := by
    have unique : row.Nodup := (List.nodup_range (n := n)).filter _
    rw [← List.toFinset_card_of_nodup unique, ← card_neighborFinset_eq_degree]
    apply card_bij (fun i _ => (f i).val)
    · intro i hi
      exact (G.mem_neighborFinset ..).mpr ((row_mem i).mp (List.mem_toFinset.mp hi)).2.symm
    · intro i hi j hj eq
      exact valid.1 i ((row_mem i).mp (List.mem_toFinset.mp hi)).1
        j ((row_mem j).mp (List.mem_toFinset.mp hj)).1 (Subtype.ext eq)
    · intro w hw
      have adj := (G.mem_neighborFinset ..).mp hw
      let x : ↥(({v} : Set V)ᶜ) := ⟨w, by simpa using adj.ne.symm⟩
      obtain ⟨i, hit⟩ := onto x
      have eq : (f i.val).val = w := congrArg Subtype.val hit
      exact ⟨i.val,List.mem_toFinset.mpr ((row_mem _).mpr ⟨i.isLt, eq ▸ adj.symm⟩),eq⟩
  let g (i : ℕ) := if i = n then v else (f i).val
  refine ⟨row, List.mem_flatMap.mpr ⟨row.length,List.mem_range.mpr (by omega),
      List.mem_sublistsLen.mpr ⟨List.filter_sublist,rfl⟩⟩,size,g,?_,?_⟩
  · intro i hi j hj eq
    by_cases ein : i = n
    · subst i
      by_contra diff
      have eq' : v = (f j).val := by simpa [g,Ne.symm diff] using eq
      exact away j eq'.symm
    · by_cases ejn : j = n
      · subst j
        exact (away i (by simpa [g,ein] using eq)).elim
      · apply valid.1 i (by omega) j (by omega)
        exact Subtype.ext (by simpa [g,ein,ejn] using eq)
  · intro uv huv
    rcases List.mem_append.mp huv with old | newEdge
    · obtain ⟨hi,hj,edge⟩ := valid.2 uv old
      have ordinary : G.Adj (f uv.1).val (f uv.2).val := edge
      exact ⟨by omega,by omega,by simpa [g,Nat.ne_of_lt hi,Nat.ne_of_lt hj] using ordinary⟩
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp newEdge
      obtain ⟨outside,edge⟩ := (row_mem i).mp hi
      exact ⟨by simpa using Nat.lt_succ_of_lt outside, by simp,
        by simpa [g,Nat.ne_of_lt outside] using edge⟩

end Erdos64Sparse
