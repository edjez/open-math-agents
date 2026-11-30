"""Enumerate dyadic-cycle-free 2-degenerate graphs of bounded edge deficit.

The optional output contains exactly the remaining equality cases with deficit
seven, 12 or 13 vertices, and maximum degree four. Each row starts with its
vertex and edge counts, followed by unordered endpoint pairs.
"""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

import networkx as nx


def refinement_key(graph):
    """Isomorphic graphs share a key. Exact isomorphism decides each merger."""
    colors = dict(graph.degree())
    for _ in range(3):
        colors = {
            v: hash((colors[v], tuple(sorted(colors[w] for w in graph[v]))))
            for v in graph
        }
    return tuple(sorted(colors.values()))


def forbidden_pair(graph, u, v):
    """A new vertex joined to u and v creates a cycle of path length plus two."""
    forbidden = set()
    length = 4
    while length <= len(graph) + 1:
        forbidden.add(length - 2)
        length *= 2
    if not forbidden:
        return False
    longest = max(forbidden)

    def visit(x, depth, seen):
        for y in graph[x]:
            if y == v:
                if depth + 1 in forbidden:
                    return True
            elif y not in seen and depth + 1 < longest:
                if visit(y, depth + 1, seen | {y}):
                    return True
        return False

    return visit(u, 0, {u})


def next_order(graphs, cap):
    buckets = defaultdict(list)
    for graph in graphs:
        n = len(graph)
        deficit = 2 * n - graph.number_of_edges()
        for degree in range(max(0, 2 + deficit - cap), 3):
            for neighbors in combinations(range(n), degree):
                if degree == 2 and forbidden_pair(graph, *neighbors):
                    continue
                child = graph.copy()
                child.add_node(n)
                child.add_edges_from((n, v) for v in neighbors)
                bucket = buckets[refinement_key(child)]
                if not any(nx.is_isomorphic(child, prior) for prior in bucket):
                    bucket.append(child)
    return [graph for bucket in buckets.values() for graph in bucket]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("deficit", type=int)
    parser.add_argument("--equality-seeds", type=Path)
    args = parser.parse_args()
    if args.deficit < 2:
        parser.error("the deficit must be at least two")
    if args.equality_seeds and args.deficit != 7:
        parser.error("equality seeds require a deficit of seven")
    graphs = [nx.empty_graph(1)]
    order = 1
    seeds = []
    while graphs:
        counts = Counter(2 * order - g.number_of_edges() for g in graphs)
        print(order, sorted(counts.items()), flush=True)
        if args.equality_seeds and order in (12, 13):
            for graph in graphs:
                if 2 * order - graph.number_of_edges() == 7 and max(dict(graph.degree()).values()) <= 4:
                    edges = sorted(tuple(sorted(e)) for e in graph.edges())
                    row = [order, len(edges), *(v for e in edges for v in e)]
                    seeds.append(" ".join(map(str, row)))
        graphs = next_order(graphs, args.deficit)
        order += 1
    print(order, "[]", flush=True)
    if args.equality_seeds:
        args.equality_seeds.write_text("\n".join(seeds) + "\n")


if __name__ == "__main__":
    main()
