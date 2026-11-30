import SnakeForestFast

/-! A group of four-cube table blocks. -/
namespace ForestAudit09

open SnakeForestFast

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b144 : block 144 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b145 : block 145 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b146 : block 146 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b147 : block 147 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b148 : block 148 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b149 : block 149 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b150 : block 150 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b151 : block 151 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b152 : block 152 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b153 : block 153 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b154 : block 154 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b155 : block 155 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b156 : block 156 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b157 : block 157 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b158 : block 158 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b159 : block 159 = true := by decide +kernel

theorem checked : (List.range 16).all (fun i => block (16*9+i)) = true := by
  have labels : List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by decide +kernel
  rw [labels]
  simp only [List.all_cons,List.all_nil,Nat.reduceMul,Nat.reduceAdd,b144,b145,b146,b147,b148,b149,b150,b151,b152,b153,b154,b155,b156,b157,b158,b159,Bool.true_and]

end ForestAudit09
