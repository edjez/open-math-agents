import CompactBridge

namespace CompactEndpoint
open PackedSubset

deriving instance Lean.ToExpr for PackedSubset.Tree

def lowWidth : ℕ := 30
def lowLength : ℕ := 17442844
def lowMask : ℕ := (1 <<< (lowWidth*lowLength))-1
def lowMid : ℕ := 1 <<< (lowWidth-1)

def lowValue : ℕ :=
  (polynomial lowWidth lowMask 44 + (lowMask / ((1 <<< lowWidth)-1))*lowMid) &&& lowMask

def lowTree : Tree := tree lowWidth 2048 14 lowValue

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def frozenTree : Tree := eval% lowTree

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem frozenTree_correct : frozenTree = lowTree := rfl

def lowAt (i : ℕ) : ℤ :=
  if i ≤ 34885686 then
    (digit lowWidth 2048 14 frozenTree (min i (34885686-i)) : ℤ) - lowMid
  else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem small_tail : tailSum lowAt 31 59 64674419 = eval% (tailSum lowAt 31 59 64674419) := by
  decide +kernel

end CompactEndpoint
