#!/usr/bin/env python3
"""Stream labeled witnesses from the SHSU catalog for MathOverflow 364816."""

import argparse
import gzip
import json
import sys
from contextlib import nullcontext


def read_catalog(path, n):
    """Yield catalog row numbers and their cover relations, one row at a time."""
    if path == "-":
        stream = nullcontext(sys.stdin)
    else:
        opener = gzip.open if path.endswith(".gz") else open
        stream = opener(path, "rt", encoding="utf-8")
    with stream as source:
        for row, line in enumerate(source, 1):
            yield row, read_tuples(json.loads(line), 2, n)


def read_tuples(data, width, n):
    if not isinstance(data, list) or any(
        not isinstance(entry, list)
        or len(entry) != width
        or any(type(i) is not int or not 0 <= i < n for i in entry)
        for entry in data
    ):
        raise ValueError(f"expected JSON arrays of {width} labels from 0 to {n - 1}")
    return [tuple(entry) for entry in data]


def requirements(n, covers):
    """Find the join and meet for every unordered incomparable pair."""
    bits = [1 << i for i in range(n)]
    above = bits.copy()
    for a, b in covers:
        above[a] |= bits[b]
    for b, bit in enumerate(bits):
        for a in range(n):
            if above[a] & bit:
                above[a] |= above[b]
    below = [sum(bits[a] for a in range(n) if above[a] & bit) for bit in bits]
    # The upper set of a join is the intersection of the two upper sets.
    joins = {mask: i for i, mask in enumerate(above)}
    meets = {mask: i for i, mask in enumerate(below)}
    if len(joins) != n:
        raise ValueError("a catalog row contains a cycle")
    try:
        return [
            (a, b, joins[above[a] & above[b]], meets[below[a] & below[b]])
            for a in range(n)
            for b in range(a + 1, n)
            if not (above[a] & bits[b] or above[b] & bits[a])
        ]
    except KeyError as error:
        raise ValueError("a catalog row has an incomparable pair without a join or meet") from error


class LabelingSearch:
    def __init__(self, n, allowed):
        self.n = n
        allowed = set(allowed)
        # The source checks both ordered versions of each incomparable pair.
        usable = [
            (a, b, j, m) for a, b, j, m in sorted(allowed)
            if len({a, b, j, m}) == 4 and (b, a, j, m) in allowed
        ]
        self.pair_count = len({(a, b) for a, b, _, _ in usable if a < b})
        self.capacity = [len({b for a, b, _, _ in usable if a == i}) for i in range(n)]
        self.placements = [tuple(1 << i for i in row) for row in usable]

    def find(self, covers):
        constraints = requirements(self.n, covers)
        if not constraints:
            return list(range(self.n))
        if len(constraints) > self.pair_count:
            return None

        degree = [0] * self.n
        for a, b, _, _ in constraints:
            degree[a] += 1
            degree[b] += 1
        # A label must have at least as many eligible partners as its vertex does.
        domains = [sum(1 << i for i, cap in enumerate(self.capacity) if cap >= d) for d in degree]
        return self._search(constraints, domains, [self.placements] * len(constraints))

    def _search(self, constraints, domains, choices):
        while True:
            old_domains = domains.copy()
            used = 0
            for domain in domains:
                if not domain:
                    return None
                if domain & (domain - 1) == 0:
                    if used & domain:
                        return None
                    used |= domain
            for i, domain in enumerate(domains):
                if domain & (domain - 1):
                    domains[i] &= ~used

            for index, (a, b, j, m) in enumerate(constraints):
                da, db, dj, dm = domains[a], domains[b], domains[j], domains[m]
                remaining = []
                sa = sb = sj = sm = 0
                for x, y, z, w in choices[index]:
                    if da & x and db & y and dj & z and dm & w:
                        remaining.append((x, y, z, w))
                        sa |= x
                        sb |= y
                        sj |= z
                        sm |= w
                if not remaining:
                    return None
                choices[index] = remaining
                domains[a], domains[b], domains[j], domains[m] = sa, sb, sj, sm

            if domains == old_domains:
                break

        unsettled = [i for i, domain in enumerate(domains) if domain & (domain - 1)]
        if not unsettled:
            return [domain.bit_length() - 1 for domain in domains]
        i = min(unsettled, key=lambda vertex: bin(domains[vertex]).count("1"))
        options = domains[i]
        while options:
            label = options & -options
            options ^= label
            branch = domains.copy()
            branch[i] = label
            answer = self._search(constraints, branch, choices.copy())
            if answer is not None:
                return answer
        return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, help="number of nodes in the catalog")
    parser.add_argument("catalog", help="catalog .txt or .txt.gz, or '-' for uncompressed stdin")
    parser.add_argument("allowed", help="JSON array of [a,b,join,meet] lists")
    args = parser.parse_args()
    if args.order < 1:
        parser.error("order must be positive")
    try:
        with open(args.allowed, encoding="utf-8") as source:
            allowed = read_tuples(json.load(source), 4, args.order)
        search = LabelingSearch(args.order, allowed)
        for row, covers in read_catalog(args.catalog, args.order):
            labels = search.find(covers)
            if labels is not None:
                print(json.dumps({
                    "catalog_row": row,
                    "labeling": labels,
                    "covers": sorted((labels[a], labels[b]) for a, b in covers),
                }))
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
