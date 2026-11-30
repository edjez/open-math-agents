"""Generate viable projected high graphs for a prescribed cubic surplus.

Output rows give h, e and e unordered endpoint pairs, using zero-based labels.
The order-by-order diagnostic reports candidates after the monotone budget
prune and how many of them require a completion check above ambient order 40.
"""
import argparse
from collections import defaultdict
from itertools import combinations
from pathlib import Path

import networkx as nx

from high_vertex_density import forbidden_pair, refinement_key


def row(graph):
    edges = sorted(tuple(sorted(e)) for e in graph.edges())
    return (len(graph), len(edges), *(v for e in edges for v in e))


def extend(graphs, limit):
    buckets = defaultdict(list)
    for graph in graphs:
        h = len(graph)
        degrees = dict(graph.degree())
        spent = 2*h - graph.number_of_edges() + sum(max(d-4, 0) for d in degrees.values())
        for degree in range(max(0, 2 + spent - limit), 3):
            for neighbors in combinations(range(h), degree):
                extra = sum(degrees[x] >= 4 for x in neighbors)
                if spent + 2 - degree + extra > limit:
                    continue
                if degree == 2 and forbidden_pair(graph, *neighbors):
                    continue
                child = graph.copy()
                child.add_node(h)
                child.add_edges_from((h, x) for x in neighbors)
                bucket = buckets[refinement_key(child)]
                if not any(nx.is_isomorphic(child, prior) for prior in bucket):
                    bucket.append(child)
    return [g for bucket in buckets.values() for g in bucket]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('surplus', type=int)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if args.surplus < 2:
        parser.error('the surplus must be at least two')
    graphs = [nx.empty_graph(1)]
    h = 1
    with args.output.open('w') as result:
        while graphs:
            need = 3*h + args.surplus > 40
            if need:
                for values in sorted(map(row, graphs)):
                    print(*values, file=result)
                result.flush()
            print(h, len(graphs), len(graphs) if need else 0, flush=True)
            h += 1
            graphs = extend(graphs, args.surplus)
        print(h, 0, 0, flush=True)


if __name__ == '__main__':
    main()
