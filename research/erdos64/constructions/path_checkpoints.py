"""Replay a longest-path census and export independently checked Lean blocks."""

from __future__ import annotations

import argparse
import ast
from dataclasses import dataclass
from itertools import combinations, islice
from pathlib import Path
import sys

from path_rotations import bad_ends, vertices
from path_trace_fast import count, rotations


@dataclass
class Branch:
    flag: int | None
    child: Node | None


@dataclass
class Node:
    mask: int
    route: int
    program: int
    branches: list[Branch]


def flag_stream(path):
    for size, word in ast.literal_eval("[" + path.read_text() + "]"):
        if size <= 0 or word < 0 or word >> size:
            raise ValueError(f"{path}: invalid flag block")
        for i in range(size):
            yield word >> i & 1


def route_endpoint(adj, route):
    """Check the explicit rotation code against the numbered graph."""
    n = len(adj)
    path = list(range(n))
    moves, reverse = divmod(route, 2)
    while moves:
        moves, instruction = divmod(moves, 2 * n + 1)
        if instruction == 0:
            raise ValueError("zero rotation instruction")
        turn, pivot = divmod(instruction - 1, n)
        if turn:
            path.reverse()
        if pivot < 2 or not (adj[path[0]] >> path[pivot] & 1):
            raise ValueError("invalid rotation chord")
        path[:pivot] = path[:pivot][::-1]
        if path[0] > path[-1]:
            path.reverse()
    return path[-1] if reverse else path[0]


def replay(directory, n, cheap):
    """Read all three streams and verify that endpoints, flags and arities agree."""
    source = directory / f"chords{cheap}"
    hints = iter((directory / f"n{n}.txt").read_bytes().strip())
    route_text = (source / f"n{n}.routes").read_text().strip()
    codes = iter(map(int, route_text.split(",")))
    flags = iter(flag_stream(source / f"n{n}.flags"))
    labels = (1 << n) - 1

    def visit(adj):
        index = next(hints) - ord("A")
        route, program = next(codes), next(codes)
        if index < 0 or route < 0 or program < 0:
            raise ValueError(f"order {n}: invalid node data")
        u = next(islice(rotations(adj), index, None))
        if route_endpoint(adj, route) != u:
            raise ValueError(f"order {n}: explicit route disagrees with rotation index {index}")
        need = (2 if u == 0 else 3) - count(adj[u])
        if need <= 0:
            raise ValueError(f"order {n}: endpoint {u} already has sufficient degree")
        choices = labels & ~(adj[u] | (1 << u) | bad_ends(adj, u))
        branches = []
        for group in reversed(list(combinations(vertices(choices), need))):
            rows = list(adj)
            blocked = False
            for i, w in enumerate(group):
                if i and bad_ends(rows, u) >> w & 1:
                    blocked = True
                    break
                rows[u] |= 1 << w
                rows[w] |= 1 << u
            flag = next(flags) if len(group) >= 2 else None
            if flag is not None and flag != int(blocked):
                raise ValueError(f"order {n}: pair flag disagrees with forbidden paths")
            branches.append(Branch(flag, None if blocked else visit(tuple(rows))))
        mask = sum(row << (n * u) for u, row in enumerate(adj))
        return Node(mask, route, program, branches)

    base = tuple(((1 << u) >> 1) | ((2 << u) & labels) for u in range(n))
    try:
        root = visit(base)
    except StopIteration as error:
        raise ValueError(f"order {n}: exhausted input stream before completing the tree") from error
    for name, stream in (("hints", hints), ("routes", codes), ("flags", flags)):
        if next(stream, None) is not None:
            raise ValueError(f"order {n}: unused trailing {name}")
    return root


def choose_cuts(root, limit):
    """Bound every local replay, sharing cut proofs whenever masks repeat."""
    cuts = {}

    def size(node):
        children = [
            (size(branch.child), branch.child)
            for branch in node.branches
            if branch.child is not None
        ]
        kept = 1 + sum(length for length, child in children if child.mask not in cuts)
        for _, child in sorted(children, key=lambda pair: pair[0], reverse=True):
            if kept <= limit:
                break
            if child.mask not in cuts:
                cuts[child.mask] = child
                kept -= sum(length for length, other in children if other.mask == child.mask)
        if kept > limit:
            raise ValueError("failed to bound checkpoint block")
        return kept

    size(root)
    return cuts


def local_stream(seed, cuts):
    nodes, flags, dependencies = [], [], {}

    def emit(node):
        nodes.extend((node.route, node.program))
        for branch in node.branches:
            if branch.flag is not None:
                flags.append(branch.flag)
            child = branch.child
            if child is None:
                continue
            if child.mask in cuts:
                dependencies[child.mask] = cuts[child.mask]
            else:
                emit(child)

    emit(seed)
    return nodes, flags, dependencies


def literal(value):
    return min(str(value), hex(value), key=len)


def list_literal(values):
    # Keep each Lean list literal below the elaborator's large-list threshold.
    chunks = ["[" + ",".join(values[i:i + 100]) + "]" for i in range(0, len(values), 100)]
    return " ++\n   ".join(chunks) if chunks else "[]"


def packed_literal(values, width, block_size):
    words = []
    for i in range(0, len(values), block_size):
        block = values[i:i + block_size]
        bits = sum(value << (width * j) for j, value in enumerate(block))
        words.append(f"({len(block)},{literal(bits)})")
    return list_literal(words)


def varints(values):
    out = []
    for value in values:
        while value >= 128:
            out.append(128 + value % 128)
            value //= 128
        out.append(value)
    return out


def compressed_seed(mask, n):
    base = n * n + 1
    codes = []
    for u in range(n):
        for v in range(u + 2, n):
            if mask >> (u * n + v) & 1:
                codes.append(u * n + v + 1)
    value = 0
    for code in reversed(codes):
        value = value * base + code
    return value


def render_order(n, cheap, root, limit):
    cuts = choose_cuts(root, limit)
    plan = {}
    fuel = n * n + 1
    output = [f"namespace Order{n}\n"]

    def plan_block(seed):
        if seed.mask in plan:
            return
        nodes, flags, dependencies = local_stream(seed, cuts)
        if len(nodes) // 2 > limit:
            raise ValueError(f"order {n}: planned block exceeds {limit} nodes")
        for child in dependencies.values():
            plan_block(child)
        plan[seed.mask] = (nodes, flags, dependencies)

    def input_literal(nodes, flags):
        return f"⟨{packed_literal(varints(nodes), 8, 128)},{packed_literal(flags, 1, 128)}⟩"

    plan_block(root)
    options = "set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n"
    output.append(f"""private def c : ProgramCuts.Config {n} Trace :=
  ⟨ChordScorer.pruner {n} {cheap}, readVarNode, ChordScorer.endpointFromCode {n}, List.isEmpty⟩
""")
    if len(plan) == 1:
        nodes, flags, _ = plan[root.mask]
        output.append(options + f"theorem checked : ProgramCuts.Block {n} (initialMask {n}) :=\n"
                      f"  ProgramCuts.checkedLeaf c {fuel} _ {input_literal(nodes, flags)} (by decide +kernel)\n")
        output.append(f"end Order{n}\n")
        print(f"order {n}: 1 block, {len(nodes) // 2} nodes", file=sys.stderr)
        return "\n".join(output)

    output.append(f"""private theorem j {{m}} (t : ProgramTrace Trace) (cs : List {{i // ProgramCuts.Block {n} i}})
    (h : ProgramCuts.checkMasked c {fuel} m (cs.map Subtype.val).contains t = true) :
    ProgramCuts.Block {n} m := compose c {fuel} t cs h
""")
    leaves = [m for m, (_, _, deps) in plan.items() if not deps]
    # Pack independent leaf checks into bounded proof declarations. The parent
    # lookup still only contains masks that are cut in that parent's stream.
    banks = []
    for m in sorted(leaves, key=lambda k: len(plan[k][0]), reverse=True):
        size = len(plan[m][0]) // 2
        for i, (load, members) in enumerate(banks):
            if load + size <= limit:
                members.append(m)
                banks[i] = (load + size, members)
                break
        else:
            banks.append((size, [m]))
    certs = {}
    for k, (_, members) in enumerate(banks):
        terms = []
        for j, m in enumerate(members):
            nodes, flags, _ = plan[m]
            terms.append(f"({literal(compressed_seed(m, n))},{input_literal(nodes, flags)})")
            certs[m] = f"a{k} {j}"
        output.append(f"private def d{k} : List (Nat × ProgramTrace Trace) :=\n  {list_literal(terms)}")
        output.append(options + f"private theorem h{k} : allLeaves c {fuel} d{k} = true := by decide +kernel")
        output.append(f"private def a{k} (i : Nat) := leafEntry c {fuel} d{k} h{k} "
                      f"⟨i % d{k}.length, Nat.mod_lt _ (by decide)⟩\n")

    inner = 0
    for mask, (nodes, flags, deps) in plan.items():
        if not deps:
            continue
        is_root = mask == root.mask
        name = "checked" if is_root else f"b{inner}"
        inner += 1
        mask_term = (f"(initialMask {n})" if is_root else
                     f"(expandSeed {n} {literal(compressed_seed(mask, n))})")
        points = list_literal([certs[m] for m in deps])
        output.append(options + f"theorem {name} : ProgramCuts.Block {n} {mask_term} :=\n"
                      f"  j {input_literal(nodes, flags)} ({points}) (by decide +kernel)\n")
        certs[mask] = f"⟨_,{name}⟩"
    output.append(f"end Order{n}\n")
    largest = max([load for load, _ in banks] + [len(nodes) // 2 for nodes, _, _ in plan.values()])
    print(f"order {n}: {len(plan)} blocks, {len(banks) + inner} checks, largest {largest} nodes", file=sys.stderr)
    return "\n".join(output)


MODULES = ("Erdos64SmallEnumeration", "Erdos64ChordPaths", "Erdos64ChordScorer", "Erdos64ProgramCuts")


def prelude(standalone):
    if not standalone:
        return "".join(f"import {module}\n" for module in MODULES[-2:])
    proofs = Path(__file__).resolve().parents[2] / "proofs"
    imports, bodies = {}, []
    for module in MODULES:
        source = (proofs / f"{module}.lean").read_text()
        lines = []
        for line in source.splitlines():
            if line.startswith("import Mathlib"):
                imports[line] = None
            elif not line.startswith("import "):
                lines.append(line)
        bodies.append("\n".join(lines))
    return "\n".join(imports) + "\n\n" + "\n\n".join(bodies) + "\n"


HELPERS = r"""
private def readByte : Trace → Option (Nat × Trace)
  | [] => none
  | (0, _) :: rest => readByte rest
  | (1, bits) :: rest => some (bits % 256, rest)
  | (k + 2, bits) :: rest => some (bits % 256, (k + 1, bits / 256) :: rest)

private def readVar : Nat → Nat → Nat → Trace → Option (Nat × Trace)
  | 0, _, _, _ => none
  | fuel + 1, acc, scale, input =>
    match readByte input with
    | none => none
    | some (byte, rest) =>
      let value := acc + byte % 128 * scale
      if byte < 128 then some (value, rest)
      else readVar fuel value (128 * scale) rest

private def readVarNode (input : Trace) : Option (Nat × Nat × Trace) := do
  let (route, rest) ← readVar 64 0 1 input
  let (program, rest) ← readVar 64 0 1 rest
  pure (route, program, rest)

private def addSeed (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, mask => mask
  | fuel + 1, code, mask =>
    if code = 0 then mask else
      let base := n * n + 1
      let i := code % base - 1
      let u := i / n
      let v := i % n
      if hu : u < n then
        if hv : v < n then
          addSeed n fuel (code / base) (addEdge mask ⟨u, hu⟩ ⟨v, hv⟩)
        else mask
      else mask

private def expandSeed (n code : Nat) : Nat := addSeed n (n * n + 1) code (initialMask n)

private def allLeaves {n : Nat} (cfg : ProgramCuts.Config n Trace) (fuel : Nat)
    (items : List (Nat × ProgramTrace Trace)) : Bool :=
  items.all (fun p => ProgramCuts.checkMasked cfg fuel (expandSeed n p.1) (fun _ => false) p.2)

private def leafEntry {n : Nat} (cfg : ProgramCuts.Config n Trace) (fuel : Nat)
    (items : List (Nat × ProgramTrace Trace)) (yes : allLeaves cfg fuel items = true)
    (i : Fin items.length) : {m // ProgramCuts.Block n m} :=
  let item := items.get i
  have mem : item ∈ items := List.mem_iff_get.mpr ⟨i, rfl⟩
  ⟨expandSeed n item.1, ProgramCuts.checkedLeaf cfg fuel _ item.2
    (List.all_eq_true.mp yes _ mem)⟩

private theorem compose {n m : Nat} (cfg : ProgramCuts.Config n Trace)
    (f : Nat) (t : ProgramTrace Trace) (cs : List {i // ProgramCuts.Block n i})
    (h : ProgramCuts.checkMasked cfg f m (cs.map Subtype.val).contains t = true) :
    ProgramCuts.Block n m :=
  ProgramCuts.checkedBlock_of_list cfg f m (cs.map Subtype.val) t
    (fun _ hmem => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hmem
      exact c.property) h
"""

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("orders", type=int, nargs="+")
    parser.add_argument("--cheap", type=int, choices=(1, 2), default=2)
    parser.add_argument("--block-size", type=int, default=100)
    parser.add_argument("--standalone", action="store_true", help="include the checker source")
    args = parser.parse_args()
    orders = sorted(set(args.orders))
    if args.block_size < 1 or orders[0] < 1:
        parser.error("orders and block size must be positive")
    print(prelude(args.standalone))
    print("namespace Erdos64SmallFiniteCertificate\n\nopen Erdos64SmallEnumeration\n")
    print(HELPERS)
    for n in orders:
        print(render_order(n, args.cheap, replay(args.directory, n, args.cheap), args.block_size))
    if orders == list(range(1, orders[-1] + 1)):
        cap = orders[-1]
        print(f"theorem finite : FiniteClaim {cap} :=\n"
              f"  ProgramCuts.finiteClaim_of_blocks {cap} ChordPaths.initialMask_base (by\n"
              "    intro n hpos hcap\n    interval_cases n")
        for n in orders:
            print(f"    · exact Order{n}.checked")
        print(f"""  )

theorem markedDegree {{V : Type*}} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V) (size : Fintype.card V ≤ {cap})
    (root_degree : 2 ≤ G.degree r) (other_degree : ∀ v, v ≠ r → 3 ≤ G.degree v) :
    HasForbidden G :=
  of_finiteClaim G finite r size root_degree other_degree
""")
    print("end Erdos64SmallFiniteCertificate")


if __name__ == "__main__":
    main()
