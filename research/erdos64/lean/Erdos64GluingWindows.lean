import Mathlib

/-! Lifting cycles through disjoint cells with consecutive transit lengths. -/
namespace Erdos64GluingWindows

open SimpleGraph Finset

theorem dyadic_in_window {lo hi : ℕ} (large : 3 ≤ lo) (dense : 2*lo-2 ≤ hi) :
    ∃ k ≥ 2, lo ≤ 2^k ∧ 2^k ≤ hi := by
  classical
  have existsPower : ∃ k : ℕ, lo ≤ 2^k := ⟨lo,(Nat.lt_two_pow_self).le⟩
  let k := Nat.find existsPower
  have above : lo ≤ 2^k := Nat.find_spec existsPower
  have kbig : 2 ≤ k := by
    by_contra! small
    interval_cases k <;> norm_num at above <;> omega
  have prior : 2^(k-1) < lo :=
    Nat.lt_of_not_ge (Nat.find_min existsPower (by omega : k-1 < k))
  have exponent : k-1+1=k := by omega
  have limit : 2^k ≤ 2*lo-2 := by
    rw [← exponent, pow_succ]
    omega
  exact ⟨k,kbig,above,limit.trans dense⟩

/-- Every integer between the sums of the lower and upper bounds is attained. -/
theorem choose_sum {I : Type*} (s : Finset I) (lo hi : I → ℕ)
    (ordered : ∀ i, lo i ≤ hi i) {n : ℕ}
    (lower : ∑ i ∈ s, lo i ≤ n) (upper : n ≤ ∑ i ∈ s, hi i) :
    ∃ f : I → ℕ, (∀ i, lo i ≤ f i ∧ f i ≤ hi i) ∧ ∑ i ∈ s, f i = n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => exact ⟨lo, fun i => ⟨le_rfl,ordered i⟩, by simpa [eq_comm] using upper⟩
  | @insert i s outside ih =>
    simp only [Finset.sum_insert outside] at lower upper
    let x := max (lo i) (n - ∑ j ∈ s, hi j)
    have hxlo : lo i ≤ x := le_max_left _ _
    have hxhi : x ≤ hi i := max_le (ordered i) (by omega)
    have leave : ∑ j ∈ s, lo j ≤ n-x := by
      have sums := Finset.sum_le_sum (s := s) (fun j _ => ordered j)
      dsimp [x]
      omega
    have enough : n-x ≤ ∑ j ∈ s, hi j := by
      have := le_max_right (lo i) (n - ∑ j ∈ s, hi j)
      change _ ≤ x at this
      omega
    obtain ⟨f,within,eqn⟩ := ih leave enough
    refine ⟨Function.update f i x, ?_, ?_⟩
    · intro j
      by_cases same : j=i
      · subst j
        simpa using And.intro hxlo hxhi
      · simpa [Function.update_of_ne same] using within j
    · rw [Finset.sum_insert outside,Function.update_self]
      have sum : ∑ j ∈ s, Function.update f i x j = ∑ j ∈ s, f j := by
        apply Finset.sum_congr rfl
        intro j mem
        have ne : j ≠ i := fun eq => outside (eq ▸ mem)
        exact Function.update_of_ne ne _ _
      rw [sum,eqn]
      have xle : x ≤ n := by dsimp [x]; omega
      omega

structure Window {V : Type*} (G : SimpleGraph V) where
  entry : V
  exit : V
  inside : Set V
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi
  walks : ∀ k, lo ≤ k → k ≤ hi → ∃ p : G.Walk entry exit,
    p.IsPath ∧ p.length+1=k ∧ ∀ v ∈ p.support, v ∈ inside

private theorem head_support {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) : p.support.head? = some x := by cases p <;> rfl

private theorem last_support {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) : p.support.getLast? = some y := by
  rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]

private theorem findSome_some {I V : Type*} (f : I → V) (l : List I) :
    l.findSome? (fun i => some (f i)) = l.head?.map f := by cases l <;> rfl

private theorem sum_to_list {I : Type*} [DecidableEq I] (i : List I) (nodup : i.Nodup)
    (f : I → ℕ) : ∑ x ∈ i.toFinset, f x = (i.map f).sum := by
  induction i with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, entries⟩ := List.nodup_cons.mp nodup
    have outside : x ∉ xs.toFinset := by simpa using fresh
    simp [Finset.sum_insert outside,ih entries]

/-- A circuit of disjoint cells realizes every length in its summed interval. -/
theorem lift {V I : Type*} [DecidableEq I] {G : SimpleGraph V} (w : I → Window G) (indices : List I)
    (distinct : indices.Nodup) (nonempty : indices ≠ [])
    (disjoint : ∀ {i j}, i ≠ j → Disjoint (w i).inside (w j).inside)
    (next : indices.IsChain (fun i j => G.Adj (w i).exit (w j).entry))
    (closing : G.Adj (w (indices.getLast nonempty)).exit (w (indices.head nonempty)).entry)
    {n : ℕ} (large : 3 ≤ n)
    (lower : ∑ i ∈ indices.toFinset, (w i).lo ≤ n)
    (upper : n ≤ ∑ i ∈ indices.toFinset, (w i).hi) :
    cycleGraph n ⊑ G := by
  classical
  obtain ⟨f,inRange,sum⟩ := choose_sum indices.toFinset
    (fun i => (w i).lo) (fun i => (w i).hi) (fun i => (w i).ordered) lower upper
  let spec i := (w i).walks (f i) (inRange i).1 (inRange i).2
  let p (i : I) : G.Walk (w i).entry (w i).exit := Classical.choose (spec i)
  have properties i : (p i).IsPath ∧ (p i).length+1=f i ∧
      ∀ v ∈ (p i).support, v ∈ (w i).inside := Classical.choose_spec (spec i)
  let nodes := indices.flatMap (fun i => (p i).support)
  have nodeCount : nodes.length = n := by
    unfold nodes
    rw [List.length_flatMap]
    have terms : indices.map (fun i => (p i).support.length) = indices.map f :=
      List.map_congr_left (fun i _ => (p i).length_support.trans (properties i).2.1)
    rw [terms, ← sum_to_list indices distinct f, sum]
  have separate : nodes.Nodup := by
    unfold nodes
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (properties i).1.support_nodup, distinct.imp ?_⟩
    intro i j ne a hi hj
    exact Set.disjoint_left.mp (disjoint ne) ((properties i).2.2 a hi) ((properties j).2.2 a hj)
  have hasNodes : nodes ≠ [] := by intro eq; rw [eq] at nodeCount; simp at nodeCount; omega
  have chain : nodes.IsChain G.Adj := by
    change (indices.map (fun i => (p i).support)).flatten.IsChain G.Adj
    rw [List.isChain_flatten (by
      intro h
      obtain ⟨i,_,eq⟩ := List.mem_map.mp h
      exact (p i).support_ne_nil eq)]
    refine ⟨?_,?_⟩
    · intro l hl
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
      exact (p i).isChain_adj_support
    · apply (List.isChain_map _).mpr
      apply next.imp
      intro i j link a ha b hb
      simp [last_support] at ha
      simp [head_support] at hb
      simpa [ha,hb] using link
  have first : nodes.head hasNodes = (w (indices.head nonempty)).entry := by
    have atFirst : nodes.head? = some (w (indices.head nonempty)).entry := by
      unfold nodes
      simp [List.head?_flatMap,head_support,findSome_some,List.head?_eq_some_head nonempty]
    exact Option.some.inj ((List.head?_eq_some_head hasNodes).symm.trans atFirst)
  have last : nodes.getLast hasNodes = (w (indices.getLast nonempty)).exit := by
    have lastFound : nodes.getLast? = some (w (indices.getLast nonempty)).exit := by
      unfold nodes
      simp [List.getLast?_flatMap,last_support,findSome_some,List.getLast?_eq_some_getLast nonempty]
    exact Option.some.inj ((List.getLast?_eq_some_getLast hasNodes).symm.trans lastFound)
  let path := Walk.ofSupport nodes hasNodes chain
  have pathOK : path.IsPath := by
    apply Walk.IsPath.mk'
    simpa [path] using separate
  have edge : G.Adj (nodes.getLast hasNodes) (nodes.head hasNodes) := by
    rw [first,last]
    exact closing
  have count : (Walk.cons edge path).length = n := by
    simp [path,Walk.length_ofSupport,nodeCount]
    omega
  refine (cycleGraph_isContained_iff (by omega)).mpr
    ⟨_,Walk.cons edge path,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using pathOK,?_⟩,count⟩
  omega

/-- The local obstruction used in the weighted-cover argument. -/
theorem lift_dyadic {V I : Type*} [DecidableEq I] {G : SimpleGraph V} (w : I → Window G) (indices : List I)
    (distinct : indices.Nodup) (nonempty : indices ≠ [])
    (disjoint : ∀ {i j}, i ≠ j → Disjoint (w i).inside (w j).inside)
    (next : indices.IsChain (fun i j => G.Adj (w i).exit (w j).entry))
    (closing : G.Adj (w (indices.getLast nonempty)).exit (w (indices.head nonempty)).entry)
    (large : 3 ≤ ∑ i ∈ indices.toFinset, (w i).lo)
    (dense : 2*(∑ i ∈ indices.toFinset, (w i).lo)-2 ≤ ∑ i ∈ indices.toFinset, (w i).hi) :
    ∃ k ≥ 2, cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨k,hk,lower,upper⟩ := dyadic_in_window large dense
  exact ⟨k,hk,lift w indices distinct nonempty disjoint next closing (large.trans lower) lower upper⟩

end Erdos64GluingWindows
