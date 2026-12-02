import Erdos64SparseBound

namespace Erdos64Sparse

/-- A binary lookup tree over short lists of successors. Internal nodes store
the number of elements in the left subtree. -/
inductive PatternTree
  | leaf (items : List Pattern)
  | node (leftCount : ℕ) (left right : PatternTree)

def PatternTree.items : PatternTree → List Pattern
  | .leaf items => items
  | .node _ left right => left.items ++ right.items

def PatternTree.lookup : PatternTree → ℕ → Option Pattern
  | .leaf items, i => items[i]?
  | .node leftCount left right, i =>
    if i < leftCount then left.lookup i else right.lookup (i-leftCount)

def PatternTree.size : PatternTree → ℕ
  | .leaf items => items.length
  | .node _ left right => left.size + right.size

theorem PatternTree.size_eq_length (tree : PatternTree) : tree.size = tree.items.length := by
  induction tree <;> simp_all [PatternTree.size,PatternTree.items]

def PatternTree.valid : PatternTree → Bool
  | .leaf _ => true
  | .node leftCount left right =>
    (leftCount == left.size) && left.valid && right.valid

theorem PatternTree.lookup_eq (tree : PatternTree) (valid : tree.valid = true) (i : ℕ) :
    tree.lookup i = tree.items[i]? := by
  induction tree generalizing i with
  | leaf => rfl
  | node count left right ihl ihr =>
    simp only [PatternTree.valid,Bool.and_eq_true,beq_iff_eq,PatternTree.size_eq_length] at valid
    simp [PatternTree.lookup,PatternTree.items,valid.1.1,List.getElem?_append,ihl valid.1.2,ihr valid.2]

end Erdos64Sparse
