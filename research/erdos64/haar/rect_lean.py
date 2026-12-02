"""Emit the checked four-square certificate in Erdos64Rectangle.lean."""

from itertools import combinations, product
from pathlib import Path
import sys

from footprints import footprint

CELLS = ((0, 0), (0, 1), (0, 2), (1, 0))


def partition_facts(partition):
    """Write each nonrepresentative's equality with its representative."""
    return [(i, representative) for i, representative in enumerate(partition) if i != representative]


def trace(patch, facts, collision, target):
    """Find just the equality inferences needed to turn one node into its child."""
    normal = lambda pair: tuple(sorted(pair))
    known = {normal(pair): None for pair in [*facts, collision]}
    known.update({(i, i): None for i in range(patch.size)})
    wanted = set(map(normal, target))
    candidates = []
    for i, j, k in product(range(patch.size), repeat=3):
        if i < k and i != j != k:
            candidates.append(((i, k), [(i, j), (j, k)], f".trans {i} {j} {k}"))
    for direction, steps in zip(("east", "north"), patch.steps):
        for (i, a), (j, b) in combinations(steps, 2):
            args = f".{direction} {i} {j} {a} {b}"
            candidates.append(((a, b), [(i, j)], f".forward {args}"))
            candidates.append(((i, j), [(a, b)], f".reverse {args}"))
    index = 0
    while not wanted <= known.keys():
        start_index = index
        for conclusion, premises, rule in candidates:
            conclusion = normal(conclusion)
            premises = list(map(normal, premises))
            if conclusion not in known and all(premise in known for premise in premises):
                known[conclusion] = (index, premises, rule)
                index += 1
        if index == start_index:
            raise ValueError(f"Unable to derive {wanted - known.keys()}")

    required = {}

    def recover(pair):
        derivation = known[pair]
        if derivation is None:
            return
        position, premises, rule = derivation
        if position not in required:
            required[position] = rule
            for premise in premises:
                recover(premise)

    for pair in wanted:
        recover(pair)
    return [required[position] for position in sorted(required)]


def render_list(items):
    return "[" + ", ".join(map(str, items)) + "]"


def wrapped_list(items, indent):
    """Wrap Lean lists between entries so each inference stays on one line."""
    chunks = []
    line = indent + "["
    for index, item in enumerate(items):
        item = str(item) + ("," if index + 1 < len(items) else "]")
        if len(line) + len(item) > 96:
            chunks.append(line.rstrip())
            line = indent + " "
        line += item + " "
    chunks.append(line.rstrip())
    return chunks


def render_vertex(patch, label):
    side = "true" if label >= patch.size else "false"
    return f"({side}, {label % patch.size})"


def generate():
    patch = footprint(CELLS)
    nodes, unsolved = patch.certify()
    if unsolved:
        raise ValueError(f"Unsolved partitions: {unsolved}")
    names = {partition: f"node{number}" for number, partition in enumerate(nodes)}
    facts = {partition: partition_facts(partition) for partition in nodes}
    ordered = sorted(nodes, key=lambda partition: len(set(partition)))
    lines = ["-- Search data from `rect_lean.py`."]
    for partition, node in nodes.items():
        lines.append(f"private def {names[partition]}Facts : List Pair := {render_list(facts[partition])}")
    for partition in ordered:
        name = names[partition]
        fact_name = f"{name}Facts"
        node = nodes[partition]
        lines.extend((
            "",
            f"private theorem {name} (P : Patch G U V F) (h : holds F {fact_name}) : HasDyadicCycle G := by",
        ))
        if "bad" in node:
            i, j = node["bad"]
            lines.append(f"  exact contradiction P {fact_name} (i := {i}) (j := {j}) (by decide) (by decide) h")
            continue
        vertices = [render_vertex(patch, label) for label in node["cycle"]]
        length = len(vertices)
        children = node["children"]
        lines.extend((
            f"  refine tryCycle P {fact_name} {vertices[0]}",
            *wrapped_list(vertices[1:], "    "),
            f"    {length.bit_length() - 1} h",
            "    (by decide) (by decide) (by decide) ?_",
            "  intro p hm he",
            "  have hp := List.mem_eraseDups.mpr hm",
            "  change p ∈",
            *wrapped_list(list(children), "    "),
            "    at hp",
            "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp",
        ))
        if len(children) > 1:
            split = ["rfl"] * len(children)
            lines.append("  rcases hp with " + " | ".join(split[:12]))
            for start in range(12, len(split), 12):
                lines.append("    | " + " | ".join(split[start:start + 12]))
        else:
            lines.append("  subst p")
        for collision, child in children.items():
            rules = trace(patch, facts[partition], collision, facts[child])
            bullet = "· " if len(children) > 1 else ""
            lines.append(f"  {bullet}exact {names[child]} P (transition P {fact_name} {names[child]}Facts {collision}")
            if rules:
                lines.extend(wrapped_list(rules, "      "))
                lines.append("      (by decide) (by decide) h he)")
            else:
                lines[-1] += " [] (by decide) (by decide) h he)"
    return "\n".join(lines)


if __name__ == "__main__":
    certificate = generate()
    if sys.argv[1:] == ["--write"]:
        lean = Path(__file__).with_name("Erdos64Rectangle.lean")
        start, end = "-- BEGIN GENERATED CERTIFICATE\n", "-- END GENERATED CERTIFICATE"
        before, rest = lean.read_text().split(start)
        _, after = rest.split(end)
        lean.write_text(before + start + certificate + "\n" + end + after)
    elif not sys.argv[1:]:
        print(certificate)
    else:
        raise SystemExit("usage: python3 -B rect_lean.py [--write]")
