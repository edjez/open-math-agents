"""Exhaustively minimize the largest member for two fixed target sets."""

from itertools import combinations, combinations_with_replacement
from json import dumps


def check(ground_size, family_size):
    universe = range(1 << ground_size)
    thresholds = range(family_size + 1)
    targets = list(combinations_with_replacement(universe, 2))
    impossible = ground_size + 1
    optimal = [[impossible] * len(targets) for _ in thresholds]
    for family in combinations_with_replacement(universe, family_size):
        cap = max(item.bit_count() for item in family)
        for threshold in thresholds:
            unions = set()
            for indices in combinations(range(family_size), threshold):
                union = 0
                for index in indices:
                    union |= family[index]
                unions.add(union)
            for i, (a, b) in enumerate(targets):
                if cap < optimal[threshold][i] and all(
                    a & union == a or b & union == b for union in unions
                ):
                    optimal[threshold][i] = cap
    for threshold in thresholds:
        for i, (a, b) in enumerate(targets):
            smaller = min(a.bit_count(), b.bit_count())
            total = smaller * (family_size - threshold + 1)
            predicted = (total + family_size - 1) // family_size
            if threshold == 0 and smaller:
                predicted = impossible
            assert predicted == optimal[threshold][i], (ground_size, family_size, threshold, a, b)
    return len(targets) * len(thresholds)


if __name__ == "__main__":
    sizes = [(n, m) for n in range(1, 4) for m in range(1, 6)]
    sizes += [(4, m) for m in range(1, 5)]
    cases = {f"n={n},m={m}": check(n, m) for n, m in sizes}
    print(dumps({"target_pairs_and_thresholds": sum(cases.values()), "cases": cases}, indent=2))
