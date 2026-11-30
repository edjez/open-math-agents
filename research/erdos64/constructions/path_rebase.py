"""Export Lean blocks that reuse earlier pairs by changing the numbered path."""

import argparse
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

from path_checkpoints import (
    HELPERS,
    list_literal,
    packed_literal,
    render_order,
    replay,
    varints,
)
from path_rotations import vertices


def patterns(n):
    """The first Hamiltonian path for each pair, in ascending DFS order."""
    full = (1 << n) - 1

    @lru_cache(maxsize=None)
    def find(mask):
        rows = [(mask >> (n * u)) & full for u in range(n)]
        found = {}

        def visit(path, used):
            u = path[-1]
            if used == full:
                neighbors = rows[u] & ~(1 << path[-2])
                if neighbors & (neighbors - 1):
                    positions = {v: i for i, v in enumerate(path)}
                    for a, b in combinations(vertices(neighbors), 2):
                        key = tuple(sorted((positions[a], positions[b])))
                        found.setdefault(key, tuple(path))
            else:
                for v in vertices(rows[u] & ~used):
                    path.append(v)
                    visit(path, used | (1 << v))
                    path.pop()

        visit([0], 1)
        return found

    return find


def root_children(n, root):
    children = {}
    for edge in root.branches:
        if edge.child is None:
            continue
        changes = edge.child.mask ^ root.mask
        pair = tuple(vertices(changes >> (n * (n - 1))))
        if len(pair) != 2 or pair[1] >= n - 2:
            return None
        expected = sum((1 << ((n - 1) * n + i)) | (1 << (i * n + n - 1)) for i in pair)
        if changes != expected or pair in children:
            return None
        children[pair] = edge.child
    return children


def subtree_size(node):
    return 1 + sum(subtree_size(edge.child) for edge in node.branches if edge.child is not None)


def encode_rebase(n, mask, path, pair):
    """Encode each step as its rank among the ascending unused neighbors."""
    full = (1 << n) - 1
    used = 1
    steps = []
    for u, v in zip(path, path[1:]):
        choices = list(vertices(((mask >> (n * u)) & full) & ~used))
        steps.append((len(choices), choices.index(v)))
        used |= 1 << v
    code = 0
    for radix, index in reversed(steps):
        code = code * radix + index
    return code * n * n + pair[0] * n + pair[1]


def rebased_stream(n, root, ready, find):
    nodes, flags, dependencies = [], [], {}
    genuine = cuts = 0

    def emit(node):
        nonlocal genuine, cuts
        if ready:
            for pair, path in find(node.mask).items():
                if pair in ready:
                    nodes.extend((0, encode_rebase(n, node.mask, path, pair)))
                    dependencies[pair] = ready[pair]
                    cuts += 1
                    return
        nodes.extend((node.route + 1, node.program))
        genuine += 1
        for edge in node.branches:
            if edge.flag is not None:
                flags.append(edge.flag)
            if edge.child is not None:
                emit(edge.child)

    emit(root)
    return nodes, flags, dependencies, genuine, cuts


def input_literal(nodes, flags):
    return f"⟨{packed_literal(varints(nodes), 8, 128)},{packed_literal(flags, 1, 128)}⟩"


OPTIONS = "set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n"


def render_rebased_order(n, cheap, root):
    children = root_children(n, root)
    if not children:
        print(render_order(n, cheap, root, 150).replace(
            f"ChordScorer.endpointFromCode {n}", f"Rotations.oracle {n}"))
        return

    find = patterns(n)
    ready = {}
    total_nodes, total_cuts, largest = 1, 0, 0
    fuel = n * n + 1
    print(f"""namespace Order{n}

private def c : ProgramCuts.Config {n} Trace :=
  ⟨ChordScorer.pruner {n} {cheap}, readVarNode, Rotations.oracle {n}, List.isEmpty⟩

private abbrev B (i j : Nat) := ProgramCuts.Block {n} (RebaseStream.seed {n} i j)

private theorem r (i j : Nat) (b : PairBank {n}) (t : ProgramTrace Trace)
    (ok : RebaseStream.check c {fuel} (RebaseStream.seed {n} i j) (pairLookup b) t = true) :
    B i j :=
  RebaseStream.checked c {fuel} _ (pairLookup b) t (pairLookup_sound b) ok
""")
    for k, pair in enumerate(sorted(children, key=lambda p: subtree_size(children[p]))):
        nodes, flags, used, genuine, cuts = rebased_stream(n, children[pair], ready, find)
        i, j = pair
        bank = list_literal([f"⟨({a},{b}),{name}⟩" for (a, b), name in used.items()])
        name = f"b{k}"
        print(OPTIONS + f"private theorem {name} : B {i} {j} :=")
        print(f"  r {i} {j} ({bank}) {input_literal(nodes, flags)} (by decide +kernel)\n")
        ready[pair] = name
        total_nodes += genuine
        total_cuts += cuts
        largest = max(largest, genuine)
    data = input_literal(
        [root.route, root.program],
        [edge.flag for edge in root.branches if edge.flag is not None],
    )
    points = list_literal([f"⟨_,{name}⟩" for name in ready.values()])
    print(OPTIONS + f"theorem checked : ProgramCuts.Block {n} (initialMask {n}) :=")
    print(f"  compose c {fuel} {data} ({points}) (by decide +kernel)")
    print(f"\nend Order{n}\n")
    print(f"order {n}: {len(ready)} pairs, {total_nodes} genuine nodes, {total_cuts} rebases, "
          f"largest child has {largest} genuine nodes", file=sys.stderr)
    find.cache_clear()


REBASE_HELPERS = r"""
private abbrev PairBank (n : Nat) :=
  List {p : Nat × Nat // ProgramCuts.Block n (RebaseStream.seed n p.1 p.2)}

private def pairLookup {n : Nat} (bank : PairBank n) (i j : Nat) : Bool :=
  bank.any (fun p => (i == p.val.1) && (j == p.val.2))

private theorem pairLookup_sound {n : Nat} (bank : PairBank n) (i j : Nat)
    (yes : pairLookup bank i j = true) : ProgramCuts.Block n (RebaseStream.seed n i j) := by
  obtain ⟨p, _, eq⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  rw [eq.1, eq.2]
  exact p.property
"""


def prelude(standalone):
    modules = ("Erdos64RebaseStream", "Erdos64ChordScorer", "Erdos64Rotations")
    if not standalone:
        return "".join(f"import {module}\n" for module in modules)
    proofs = Path(__file__).resolve().parents[2] / "proofs"
    imports, bodies, seen = {}, [], set()

    def add(module):
        if module in seen:
            return
        seen.add(module)
        body = []
        for line in (proofs / f"{module}.lean").read_text().splitlines():
            if line.startswith("import "):
                dependency = line.split()[1]
                if (proofs / f"{dependency}.lean").is_file():
                    add(dependency)
                else:
                    imports[line] = None
            else:
                body.append(line)
        bodies.append("\n".join(body))

    for module in modules:
        add(module)
    return "\n".join(imports) + "\n\n" + "\n\n".join(bodies) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("orders", type=int, nargs="+")
    parser.add_argument("--cheap", type=int, choices=(1, 2), default=1)
    parser.add_argument("--standalone", action="store_true")
    args = parser.parse_args()
    orders = sorted(set(args.orders))
    if orders[0] < 1:
        parser.error("orders must be positive")
    print(prelude(args.standalone))
    print("namespace Erdos64SmallFiniteCertificate\n\nopen Erdos64SmallEnumeration\n")
    print(HELPERS)
    print(REBASE_HELPERS)
    for n in orders:
        render_rebased_order(n, args.cheap, replay(args.directory, n, args.cheap))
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
