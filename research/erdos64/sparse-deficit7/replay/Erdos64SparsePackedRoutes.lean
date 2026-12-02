import Erdos64SparseBound

namespace Erdos64Sparse

private def routeDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | len+1, packed => packed % 16 :: routeDigits len (packed / 16)

/-- The low 12 bits select a continuation representative, with zero
indicating a cycle. The next four bits store the route length. The remaining
base-16 digits are the vertices of the route. -/
def decodePackedStep (row : List ℕ) (packed : ℕ) : Step :=
  let next := packed % 4096
  let len := (packed / 4096) % 16
  let route := routeDigits len (packed / 65536)
  ⟨row, if next = 0 then none else some (next - 1), route⟩

/-- One packed entry per possible neighborhood, in canonical row order. -/
def decodePackedSteps (n : ℕ) (packed : List ℕ) : List Step :=
  (options n).zipWith decodePackedStep packed

end Erdos64Sparse
