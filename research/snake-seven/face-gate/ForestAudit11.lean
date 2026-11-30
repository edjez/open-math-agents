import SnakeForestFast

/-! A group of four-cube table blocks. -/
namespace ForestAudit11

open SnakeForestFast

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b176 : block 176 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b177 : block 177 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b178 : block 178 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b179 : block 179 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b180 : block 180 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b181 : block 181 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b182 : block 182 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b183 : block 183 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b184 : block 184 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b185 : block 185 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b186 : block 186 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b187 : block 187 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b188 : block 188 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b189 : block 189 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b190 : block 190 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem b191 : block 191 = true := by decide +kernel

theorem checked : (List.range 16).all (fun i => block (16*11+i)) = true := by
  have labels : List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by decide +kernel
  rw [labels]
  simp only [List.all_cons,List.all_nil,Nat.reduceMul,Nat.reduceAdd,b176,b177,b178,b179,b180,b181,b182,b183,b184,b185,b186,b187,b188,b189,b190,b191,Bool.true_and]

end ForestAudit11
