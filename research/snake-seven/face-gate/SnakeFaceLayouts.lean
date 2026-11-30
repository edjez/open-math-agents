import SnakeFaces

/-! In a four-face bound, any coordinate permutation supplies another valid partition. -/
namespace SnakeFaceLayouts

open SnakeFaces SnakeForest SevenSnake SnakeInBox Finset symmDiff

def encode (keep : Cell → Bool) : List Cell → Nat
  | [] => 0
  | i::rest => (if keep i then 1 <<< i.val else 0) ||| encode keep rest

private theorem encoded_bit (keep : Cell → Bool) (i : Cell) (xs : List Cell) :
    (encode keep xs).testBit i.val = (xs.contains i && keep i) := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    by_cases eq : x = i
    · subst x
      cases flag : keep i <;>
        simp [encode,Nat.testBit_or,Nat.shiftLeft_eq,flag,ih]
    · have different : x.val ≠ i.val := fun h => eq (Fin.ext h)
      cases flag : keep x <;>
        simp [encode,Nat.testBit_or,Nat.shiftLeft_eq,flag,Ne.symm eq,different,ih]

private theorem encoded_bound (keep : Cell → Bool) (xs : List Cell) :
    encode keep xs < 65536 := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    unfold encode
    apply Nat.or_lt_two_pow (n := 16) _ ih
    cases keep x
    · decide +revert
    · simp only [if_true]
      rw [Nat.shiftLeft_eq,Nat.one_mul]
      exact Nat.pow_lt_pow_right (by decide) x.isLt

def permPacked (axes : Equiv.Perm (Fin 7)) : Packed ≃ Packed where
  toFun u := pack ((unpack u).map axes.toEmbedding)
  invFun u := pack ((unpack u).map axes.symm.toEmbedding)
  left_inv u := by simp [unpack_pack,pack_unpack,Finset.map_map]
  right_inv u := by simp [unpack_pack,pack_unpack,Finset.map_map]

private theorem perm_edge (axes : Equiv.Perm (Fin 7)) {u v : Packed}
    (h : (Hypercube 7).Adj (unpack u) (unpack v)) :
    (Hypercube 7).Adj (unpack (permPacked axes u)) (unpack (permPacked axes v)) := by
  have map_diff (x y : Vtx) :
      (x ∆ y).map axes.toEmbedding = x.map axes.toEmbedding ∆ y.map axes.toEmbedding := by
    simp only [Finset.symmDiff_def,Finset.map_union,Finset.map_sdiff]
  rw [cube_adj] at h ⊢
  simpa only [permPacked,Equiv.coe_fn_mk,unpack_pack,← map_diff,Finset.card_map] using h

def permute (axes : Equiv.Perm (Fin 7)) (layout : FaceLayout) : FaceLayout where
  label := layout.label.trans (permPacked axes)
  available ban f := encode
    (fun i => !ban.testBit ((permPacked axes) (layout.label (f,i))).val) (List.finRange 16)
  bounded ban f := encoded_bound _ _
  present ban f i := by
    rw [encoded_bit]
    simp
  edge _ _ _ h := perm_edge axes (layout.edge _ _ _ h)

/-- A coordinate swap acts on vertex bits in two disjoint halves that exchange
positions at one fixed offset. The fields test the reindexing on 128 labels. -/
structure AxisSwap where
  axes : Equiv.Perm (Fin 7)
  shift : Nat
  low : Nat
  positions : ∀ (k : Packed),
    (permPacked axes k).val =
      if low.testBit k.val then shift + k.val
      else if decide (shift ≤ k.val) && low.testBit (k.val-shift) then k.val-shift
      else k.val
  disjoint : ∀ (k : Packed),
    (low.testBit k.val && (decide (shift ≤ k.val) && low.testBit (k.val-shift))) = false

def transpose (step : AxisSwap) (mask : Nat) : Nat :=
  let changed := ((mask >>> step.shift) ^^^ mask) &&& step.low
  mask ^^^ changed ^^^ (changed <<< step.shift)

theorem transpose_spec (step : AxisSwap) (mask : Nat) (k : Packed) :
    (transpose step mask).testBit k.val = mask.testBit (permPacked step.axes k).val := by
  unfold transpose
  simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  rw [step.positions]
  have disjoint := step.disjoint k
  cases low : step.low.testBit k.val <;>
    by_cases enough : step.shift ≤ k.val <;>
      cases high : step.low.testBit (k.val-step.shift) <;>
        simp [low,enough,high] at disjoint ⊢
  all_goals
    cases original : mask.testBit k.val <;>
      cases below : mask.testBit (k.val-step.shift) <;>
        cases above : mask.testBit (step.shift+k.val) <;> rfl

def fastPermute (step : AxisSwap) (layout : FaceLayout) : FaceLayout where
  label := layout.label.trans (permPacked step.axes)
  available mask f := layout.available (transpose step mask) f
  bounded _ _ := layout.bounded _ _
  present mask face i := by rw [layout.present,transpose_spec]; rfl
  edge _ _ _ h := perm_edge step.axes (layout.edge _ _ _ h)

def swap04 : AxisSwap where
  axes := Equiv.swap 0 4
  shift := 15
  low := 3461478421054147158229952621488810
  positions := by decide +kernel
  disjoint := by decide +kernel

def swap15 : AxisSwap where
  axes := Equiv.swap 1 5
  shift := 30
  low := 63382529996654074819303492812
  positions := by decide +kernel
  disjoint := by decide +kernel

def swap25 : AxisSwap where
  axes := Equiv.swap 2 5
  shift := 28
  low := 74567682349004793905062932720
  positions := by decide +kernel
  disjoint := by decide +kernel

def swap36 : AxisSwap where
  axes := Equiv.swap 3 6
  shift := 56
  low := 18374966859414961920
  positions := by decide +kernel
  disjoint := by decide +kernel

def second : FaceLayout := fastPermute swap04 (fastPermute swap15 contiguous)

def third : FaceLayout := fastPermute swap25 (fastPermute swap36 contiguous)

end SnakeFaceLayouts
