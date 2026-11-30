import SevenSnake
import SnakeForest

/-! Sum certified upper bounds over the eight four-dimensional faces of a seven-cube. -/
namespace SnakeFaces

open Finset SimpleGraph SnakeInBox SevenSnake SnakeForest

abbrev Packed := Fin 128
abbrev Face := Fin 8

def unpack (v : Packed) : Vtx := univ.filter (fun i => v.val.testBit i.val)

def pack (v : Vtx) : Packed := ⟨code v, (by decide +kernel : ∀ x : Vtx, code x < 128) v⟩

theorem unpack_pack : ∀ v : Vtx, unpack (pack v) = v := by decide +kernel

theorem pack_unpack : ∀ v : Packed, pack (unpack v) = v := by decide +kernel

def codec : Vtx ≃ Packed := ⟨pack,unpack,unpack_pack,pack_unpack⟩

private theorem ordered_path {a b : Vtx} (p : (Hypercube 7).Walk a b) (hp : p.IsPath)
    (hi : p.toSubgraph.IsInduced) : Ordered (Hypercube 7).Adj p.support.toFinset := by
  refine ⟨p.support.idxOf, ?_, ?_⟩
  · intro v hv w hw same
    change p.support.idxOf v = p.support.idxOf w at same
    rw [← p.getVert_support_idxOf (List.mem_toFinset.mp hv),
      ← p.getVert_support_idxOf (List.mem_toFinset.mp hw), same]
  · intro x hx y hy edge
    have hx' := p.mem_verts_toSubgraph.mpr (List.mem_toFinset.mp hx)
    have hy' := p.mem_verts_toSubgraph.mpr (List.mem_toFinset.mp hy)
    obtain ⟨i,pair,lt⟩ := p.toSubgraph_adj_iff.mp (hi hx' hy' edge)
    have position (t : ℕ) (bound : t ≤ p.length) : p.support.idxOf (p.getVert t) = t := by
      rw [p.getVert_eq_support_getElem bound]
      exact hp.support_nodup.idxOf_getElem _ _
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at pair
    rcases pair with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · left
      change p.support.idxOf x + 1 = p.support.idxOf y
      rw [← hx, ← hy, position i (by omega), position (i+1) (by omega)]
    · right
      change p.support.idxOf y + 1 = p.support.idxOf x
      rw [← hx, ← hy, position i (by omega), position (i+1) (by omega)]

/-- A layout identifies the eight faces with a partition of all encoded vertices.
The mask extractor can use packed shifts or a verified vertex permutation. -/
structure FaceLayout where
  label : (Face × Cell) ≃ Packed
  available : ℕ → Face → ℕ
  bounded : ∀ ban f, available ban f < 65536
  present : ∀ ban f i, (available ban f).testBit i.val = !ban.testBit (label (f,i)).val
  edge : ∀ f i j, adjacent i j →
    (Hypercube 7).Adj (unpack (label (f,i))) (unpack (label (f,j)))

def contiguousLabel : (Face × Cell) ≃ Packed where
  toFun v := ⟨16 * v.1.val + v.2.val, by have := v.1.isLt; have := v.2.isLt; omega⟩
  invFun v := (⟨v.val / 16, by have := v.isLt; omega⟩,
    ⟨v.val % 16, Nat.mod_lt _ (by decide)⟩)
  left_inv v := by
    apply Prod.ext
    · apply Fin.ext
      change (16*v.1.val+v.2.val) / 16 = v.1.val
      have := v.2.isLt
      omega
    · apply Fin.ext
      change (16*v.1.val+v.2.val) % 16 = v.2.val
      have := v.2.isLt
      omega
  right_inv v := by apply Fin.ext; change 16 * (v.val / 16) + v.val % 16 = _; omega

def contiguousMask (ban : ℕ) (f : Face) : ℕ :=
  65535 ^^^ ((ban >>> (16 * f.val)) % 65536)

theorem contiguousPresent (ban : ℕ) (f : Face) (i : Cell) :
    (contiguousMask ban f).testBit i.val = !ban.testBit (contiguousLabel (f,i)).val := by
  have ones : (65535 : ℕ).testBit i.val = true := by
    rw [show (65535 : ℕ) = 2^16-1 by decide, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true i.isLt
  unfold contiguousMask
  rw [Nat.testBit_xor, ones]
  have cut : (((ban >>> (16*f.val)) % 65536).testBit i.val) =
      (ban >>> (16*f.val)).testBit i.val := by
    rw [show (65536 : ℕ) = 2^16 by decide, Nat.testBit_mod_two_pow,
      decide_eq_true i.isLt, Bool.true_and]
  rw [cut, Nat.testBit_shiftRight]
  change (true ^^ ban.testBit (16*f.val+i.val)) = !ban.testBit (16*f.val+i.val)
  cases ban.testBit (16*f.val+i.val) <;> rfl

def contiguous : FaceLayout where
  label := contiguousLabel
  available := contiguousMask
  bounded ban f := Nat.xor_lt_two_pow (n := 16) (by decide) (Nat.mod_lt _ (by decide))
  present := contiguousPresent
  edge := by
    simp only [cube_adj]
    decide +kernel

def bound (layout : FaceLayout) (upper : ℕ → ℕ) (ban : ℕ) : ℕ :=
  ∑ f : Face, upper (layout.available ban f)

private def chosen (layout : FaceLayout) (A : Finset Packed) (f : Face) : Finset Cell :=
  univ.filter (fun i => layout.label (f,i) ∈ A)

private theorem fiber_count (layout : FaceLayout) (A : Finset Packed) (f : Face) :
    (A.filter (fun x => (layout.label.symm x).1 = f)).card = (chosen layout A f).card := by
  let e : Cell ↪ Packed := ⟨fun i => layout.label (f,i), fun _ _ h =>
    congrArg Prod.snd (layout.label.injective h)⟩
  have setEq : (chosen layout A f).map e = A.filter (fun x => (layout.label.symm x).1 = f) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, chosen, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      refine ⟨hi,?_⟩
      change (layout.label.symm (layout.label (f,i))).1 = f
      simp
    · rintro ⟨hx,face⟩
      let i := (layout.label.symm x).2
      have lab : layout.label (f,i) = x := by
        rw [← face]
        exact layout.label.apply_symm_apply x
      exact ⟨i,lab.symm ▸ hx,lab⟩
  rw [← setEq, Finset.card_map]

private theorem partition_card (layout : FaceLayout) (A : Finset Packed) :
    A.card = ∑ f : Face, (chosen layout A f).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun u => (layout.label.symm u).1) (t := (univ : Finset Face))
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro f _
  exact fiber_count layout A f

theorem mask_bound_sound (layout : FaceLayout) (upper : ℕ → ℕ) (ban : ℕ)
    (valid : ∀ face (choices : Finset Cell), choices ⊆ vertices (layout.available ban face) →
      Ordered adjacent choices → choices.card ≤ upper (layout.available ban face))
    {a b : Vtx} (p : (Hypercube 7).Walk a b) (hp : p.IsPath) (hi : p.toSubgraph.IsInduced)
    (f : Frame) (available : TailAvailable p f ban) : p.length ≤ bound layout upper ban := by
  let e : Vtx ≃ Packed := (Equiv.ofBijective f.f
    ⟨f.f.injective,Finite.surjective_of_injective f.f.injective⟩).trans codec
  let tail := p.support.toFinset.erase a
  let A := tail.map e.toEmbedding
  have cardinal : A.card = p.length := by
    simp [A,tail,Finset.card_erase_of_mem,List.toFinset_card_of_nodup hp.support_nodup]
  obtain ⟨pos,inj,step⟩ := ordered_path p hp hi
  have lift_mem {v : Packed} (mem : v ∈ A) : e.symm v ∈ tail := by
    obtain ⟨w,hw,eq⟩ := Finset.mem_map.mp mem
    change e w = v at eq
    rwa [← eq, e.symm_apply_apply]
  have lift_adj {u v : Packed} (edge : (Hypercube 7).Adj (unpack u) (unpack v)) :
      (Hypercube 7).Adj (e.symm u) (e.symm v) := by
    have label (w : Packed) : f.f (e.symm w) = unpack w := by
      have eq := e.apply_symm_apply w
      change pack (f.f (e.symm w)) = w at eq
      simpa only [unpack_pack] using congrArg unpack eq
    apply (cube_adj _ _).mpr
    rw [← f.dist, label, label]
    exact (cube_adj _ _).mp edge
  rw [← cardinal, partition_card layout A]
  apply Finset.sum_le_sum
  intro face _
  let v (i : Cell) := e.symm (layout.label (face,i))
  have member (i : Cell) (mem : i ∈ chosen layout A face) : v i ∈ tail :=
    lift_mem (Finset.mem_filter.mp mem).2
  apply valid face
  · intro i mem
    have hm := Finset.mem_erase.mp (member i mem)
    have test := available (v i) (List.mem_toFinset.mp hm.2) hm.1
    have hpack : code (f.f (v i)) = (layout.label (face,i)).val :=
      congrArg Fin.val (e.apply_symm_apply (layout.label (face,i)))
    rw [hpack] at test
    simp [vertices,layout.present,test]
  · refine ⟨pos ∘ v, ?_, ?_⟩
    · intro i hi j hj eq
      have same := inj (Finset.mem_erase.mp (member i hi)).2
        (Finset.mem_erase.mp (member j hj)).2 eq
      exact congrArg Prod.snd (layout.label.injective (e.symm.injective same))
    · intro i hi j hj edge
      exact step _ (Finset.mem_erase.mp (member i hi)).2 _
        (Finset.mem_erase.mp (member j hj)).2 (lift_adj (layout.edge _ _ _ edge))

theorem bound_sound (layout : FaceLayout) {upper witness : ℕ → ℕ}
    (valid : ValidTable upper witness) : BoundsAvailable (bound layout upper) := by
  intro a b p hp hi f ban available
  apply mask_bound_sound layout upper ban _ p hp hi f available
  intro face A sub order
  exact table_sound valid (layout.bounded _ _) sub order

theorem forest_gate_sound (layout : FaceLayout) {upper witness : ℕ → ℕ}
    (valid : ValidTable upper witness) : GateSound (boundGate (bound layout upper)) :=
  boundGate_sound (bound_sound layout valid)

end SnakeFaces
