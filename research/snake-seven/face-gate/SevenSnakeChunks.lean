import SevenSnake

/-! Index the certified normalized frontier by consecutive rank intervals. -/
namespace SevenSnake

def rankBatch {α : Type} (data : List α) (width index : ℕ) : List α :=
  (data.drop (width*index)).take width

theorem rankBatch_cover {α : Type} {data : List α} {width batches : ℕ}
    (positive : 0 < width) (coverage : data.length ≤ width*batches)
    {item : α} (member : item ∈ data) :
    ∃ j < batches, item ∈ rankBatch data width j := by
  obtain ⟨i,hi,at_i⟩ := List.mem_iff_getElem.mp member
  let j := i / width
  let k := i % width
  have lt : i < width*batches := hi.trans_le coverage
  have j_lt : j < batches := Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using lt)
  have k_lt : k < width := Nat.mod_lt _ positive
  have index : width*j+k = i := Nat.div_add_mod i width
  have hlen : k < (rankBatch data width j).length := by
    simp only [rankBatch,List.length_take,List.length_drop]
    omega
  refine ⟨j,j_lt,List.mem_iff_getElem.mpr ⟨k,hlen,?_⟩⟩
  simp only [rankBatch,List.getElem_take,List.getElem_drop,index]
  exact at_i

def checkedBatch (beforeGate afterGate : Gate) (h d width index : ℕ) : Bool :=
  (rankBatch (gatedFringe beforeGate d h rootState) width index).all
    (fun s => !(dfsWith afterGate d s))

theorem h2_of_checked_batches {beforeGate afterGate : Gate}
    (safeBefore : GateSound beforeGate) (safeAfter : GateSound afterGate)
    (h d width batches : ℕ) (depth : d+h = 51) (positive : 0 < width)
    (coverage : (gatedFringe beforeGate d h rootState).length ≤ width*batches)
    (checked : ∀ j < batches, checkedBatch beforeGate afterGate h d width j = true) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1.H2 := by
  apply h2_of_gated_frontier safeBefore safeAfter h d depth
  intro s known
  obtain ⟨j,lt,member⟩ := rankBatch_cover positive coverage known
  have box := List.all_eq_true.mp (checked j lt) s member
  simpa using box

end SevenSnake
