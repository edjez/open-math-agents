import Mathlib

namespace Cage70.Census
abbrev I := Fin 16
abbrev Row := List Bool
abbrev Table := List Row

/-- Earlier rows distinguish two columns as soon as their entries differ. -/
def sameColumns (p : Table) (a b : ℕ) : Bool :=
  p.all fun r => r[a]?.getD false == r[b]?.getD false

/-- Symmetry and the zero diagonal fix the lower triangle. In the upper
triangle, vertices with equal earlier columns are numbered with neighbors first. -/
def allow (p : Table) (r : Row) (b : Bool) : Bool :=
  let i := p.length
  let j := r.length
  if j < i then b == (p[j]?.getD [])[i]?.getD false
  else if j = i then !b
  else if i+1 < j && sameColumns p (j-1) j then !b || r[j-1]?.getD false
  else true

def extend (p : Table) (r : Row) : List Row :=
  ([false,true].filter (allow p r)).map fun b => r ++ [b]

def candidates (p : Table) : ℕ → List Row
  | 0 => [[]]
  | k+1 => (candidates p k).flatMap (extend p)

def overlap (a b : Row) : ℕ := (a.zipWith and b).count true

def fits (p : Table) (r : Row) : Bool :=
  r.count true == 6 && p.all (fun s => overlap s r == 2)

def next (p : Table) : List Table :=
  ((candidates p 16).filter (fits p)).map fun r => p ++ [r]

def census : ℕ → List Table
  | 0 => [[]]
  | n+1 => (census n).flatMap next

def rows (B : I → I → Bool) : Table := List.ofFn fun i => List.ofFn (B i)

def Canonical (B : I → I → Bool) : Prop :=
  ∀ (i j k : I), i < j → j < k → (∀ t < i, B t j = B t k) →
    B i k = true → B i j = true

/-- Take a lexicographically greatest relabeling of the full adjacency table. -/
theorem canonical_numbering (B : I → I → Bool) :
    ∃ p : Equiv.Perm I, Canonical (fun i j => B (p i) (p j)) := by
  classical
  let key (p : Equiv.Perm I) : Lex (I → Lex (I → Bool)) :=
    toLex fun i => toLex fun j => B (p i) (p j)
  obtain ⟨p,_,maximal⟩ := Finset.exists_max_image Finset.univ key Finset.univ_nonempty
  refine ⟨p, ?_⟩
  intro i j k ij jk prev on
  by_contra off
  let sw := Equiv.swap j k
  let q := sw.trans p
  have swfix (a : I) (aj : a < j) : sw a = a :=
    Equiv.swap_apply_of_ne_of_ne (ne_of_lt aj) (ne_of_lt (aj.trans jk))
  have better : key p < key q := by
    refine ⟨i, ?_, ?_⟩
    · intro t ti
      apply congrArg toLex
      funext a
      change B (p t) (p a) = B (p (sw t)) (p (sw a))
      rw [swfix t (ti.trans ij)]
      by_cases e : a = j
      · subst a
        simpa [sw] using prev t ti
      by_cases e' : a = k
      · subst a
        simpa [sw] using (prev t ti).symm
      rw [show sw a = a from Equiv.swap_apply_of_ne_of_ne e e']
    · refine ⟨j, ?_, ?_⟩
      · intro t tj
        change B (p i) (p t) = B (p (sw i)) (p (sw t))
        rw [swfix i ij,swfix t tj]
      · change B (p i) (p j) < B (p (sw i)) (p (sw j))
        rw [swfix i ij, show sw j = k from Equiv.swap_apply_left _ _]
        cases h : B (p i) (p j) <;> simp_all
  exact (not_lt_of_ge (maximal q (Finset.mem_univ _))) better

theorem enumerate_row (p : Table) (r : Row) (n : ℕ) (hn : n ≤ r.length)
    (h : ∀ j (hj : j < n), allow p (r.take j) r[j] = true) :
    r.take n ∈ candidates p n := by
  induction n with
  | zero => simp [candidates]
  | succ n ih =>
    rw [candidates,List.mem_flatMap]
    refine ⟨r.take n, ih (by omega) (fun j hj => h j (by omega)), ?_⟩
    rw [extend,List.mem_map]
    refine ⟨r[n], List.mem_filter.mpr ⟨by cases r[n] <;> simp, h n (by omega)⟩, ?_⟩
    exact List.take_concat_get' r n (by omega)

theorem enumerate_table (t : Table) (n : ℕ) (hn : n ≤ t.length)
    (h : ∀ i (hi : i < n), t[i].length = 16 ∧ fits (t.take i) t[i] = true ∧
      ∀ j (hj : j < t[i].length), allow (t.take i) (t[i].take j) t[i][j] = true) :
    t.take n ∈ census n := by
  induction n with
  | zero => simp [census]
  | succ n ih =>
    rw [census,List.mem_flatMap]
    refine ⟨t.take n, ih (by omega) (fun i hi => h i (by omega)), ?_⟩
    obtain ⟨len,good,bits⟩ := h n (by omega)
    rw [next,List.mem_map]
    refine ⟨t[n], List.mem_filter.mpr ⟨?_,good⟩, ?_⟩
    · have z := enumerate_row (t.take n) t[n] 16 (by omega) (fun j hj => bits j (by omega))
      simpa [← len] using z
    · exact List.take_concat_get' t n (by omega)


theorem census_complete (B : I → I → Bool) (sym : ∀ i j, B i j = B j i)
    (diag : ∀ i, B i i = false) (canon : Canonical B)
    (deg : ∀ i, (List.ofFn (B i)).count true = 6)
    (common : ∀ i j, i ≠ j → overlap (List.ofFn (B i)) (List.ofFn (B j)) = 2) :
    rows B ∈ census 16 := by
  let t := rows B
  have tl : t.length = 16 := by simp [t,rows]
  have tr (i : ℕ) (hi : i < t.length) : t[i] = List.ofFn (B ⟨i, by omega⟩) := by
    simp only [t,rows,List.getElem_ofFn]
  suffices z : t.take 16 ∈ census 16 by simpa [← tl] using z
  apply enumerate_table t 16 (by omega)
  intro i hi
  let ix : I := ⟨i,hi⟩
  have ti : i < t.length := by omega
  have rowlen : t[i].length = 16 := by simp [tr i ti]
  refine ⟨rowlen, ?_, ?_⟩
  · simp only [fits,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
    refine ⟨by simpa [tr i ti] using deg ix, ?_⟩
    intro r hr
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hr
    have ji : j < i := lt_of_lt_of_le hj (List.length_take_le _ _)
    rw [List.getElem_take,tr j (by omega),tr i ti]
    exact common _ _ (fun e => (ne_of_lt ji) (congrArg Fin.val e))
  · intro j hj
    have j16 : j < 16 := by omega
    let jx : I := ⟨j,j16⟩
    have pLen : (t.take i).length = i := by simp [tl, Nat.min_eq_left (by omega : i ≤ 16)]
    have rLen : (t[i].take j).length = j := by simp [rowlen,Nat.min_eq_left (by omega : j ≤ 16)]
    have bit : t[i][j] = B ix jx := by simp only [ix,jx,tr i ti,List.getElem_ofFn]
    simp only [allow,pLen,rLen,bit]
    split_ifs with lower equal act
    · have hp : j < (t.take i).length := by omega
      simp only [List.getElem?_eq_getElem hp, Option.getD_some, List.getElem_take,
        tr j (by omega),List.getElem?_ofFn,hi, ↓reduceDIte,beq_iff_eq]
      exact sym _ _
    · subst j
      simp [ix,jx,diag]
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at act
      have predlt : j-1 < j := by omega
      let kx : I := ⟨j-1,by omega⟩
      have hp : j-1 < (t[i].take j).length := by omega
      rw [List.getElem?_eq_getElem hp]
      simp only [Option.getD_some,List.getElem_take,tr i ti,List.getElem_ofFn,Bool.or_eq_true,Bool.not_eq_true']
      by_cases on : B ix jx = true
      · right
        apply canon ix kx jx (by change i < j-1; omega) (by exact predlt) _ on
        intro a ai
        have inRange : a.val < (t.take i).length := by rw [pLen]; exact ai
        have ss := List.all_eq_true.mp act.2 (t.take i)[a.val] (List.getElem_mem inRange)
        simpa only [List.getElem_take,tr a.val (by omega),List.getElem?_ofFn,j16,show j-1<16 by omega, ↓reduceDIte, Option.getD_some, beq_iff_eq,kx,jx,Fin.eta] using ss
      · left
        cases e : B ix jx <;> simp_all
    · rfl


def decode (m : ℕ) (i : I) : Bool := m.testBit i.val

def decodeTable (codes : List ℕ) : Table := codes.map fun m => List.ofFn (decode m)

def table0 := decodeTable [126, 909, 7179, 57351, 9441, 18769, 37425, 10002, 19106, 37314, 14484, 21796, 36420, 50328, 43304, 29256]

def table1 := decodeTable [126, 909, 3219, 12579, 21573, 43081, 49713, 27142, 38410, 49602, 39188, 42148, 25880, 22696, 13008, 3936]


set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem exhaustive : (census 16).all (fun t => t == table0 || t == table1) = true := by
  decide +kernel

end Cage70.Census
