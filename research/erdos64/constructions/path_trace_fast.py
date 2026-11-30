"""Generate and replay preorder hints for the bounded longest-path checker.

Full-rule streams with the default rotation cap use the public checker unmodified. Lookahead ranks endpoints
by the number of children, grandchildren, and further descendants in the next
chosen number of levels. A beam, when requested, limits the deep comparison to
the best endpoints by two-step cost. These are producer choices only.
Unrestricted rotation fallback is an experiment and requires matching endpoint
recovery when any state uses more than the public 100 rotations.

Audit mode independently reconstructs every ordered child list with the
reference endpoint order and full cycle pruner. Optional cheap-hint tokens
need a matching consumer: token n+i requests endpoint i using only the short
pruner and the requested bound on the number of chords of a length-15 path.
A cheap token is emitted only after its child list matches the full one.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
import argparse

from path_rotations import bad_ends, vertices
from path_trace import endpoint_order, pack


def count(bits):
    return bin(bits).count("1")


def rotations(adj, limit=100, work=False):
    """Yield exactly the reference rotation order, stopping on demand."""
    queue = [tuple(range(len(adj)))]
    seen = set(queue)
    found = set()
    for j, p in enumerate(queue):
        if j == limit:
            break
        for q in (p, p[::-1]):
            if q[0] not in found:
                found.add(q[0])
                yield (q[0], j + 1) if work else q[0]
        for q in (p, p[::-1]):
            for i in range(2, len(q)):
                if adj[q[0]] >> q[i] & 1:
                    r = q[i-1::-1] + q[i:]
                    if r[0] > r[-1]:
                        r = r[::-1]
                    if r not in seen:
                        seen.add(r)
                        queue.append(r)


def path_ends(adj, root, lengths):
    limit = max(lengths)
    ends = 0

    def walk(v, seen, depth):
        nonlocal ends
        if depth in lengths:
            ends |= 1 << v
        if depth < limit:
            options = adj[v] & ~seen
            while options:
                bit = options & -options
                options -= bit
                walk(bit.bit_length() - 1, seen | bit, depth + 1)

    walk(root, 1 << root, 0)
    return ends


def intervals(n):
    return [[((1 << (abs(a - b) + 1)) - 1) << min(a, b) for b in range(n)] for a in range(n)]


def chord_ends(adj, root, budget, segments):
    """Length-15 paths with at most budget nonconsecutive edges."""
    n = len(adj)
    chord_rows = [row & ~((1 << i) >> 1 | (2 << i)) for i, row in enumerate(adj)]
    pivots = [i for i, row in enumerate(chord_rows) if row]
    ends = 0

    def extend(v, previous, left, chords):
        nonlocal ends
        for end in {v - left, v + left}:
            if 0 <= end < n and not previous & segments[v][end]:
                ends |= 1 << end
        if not chords:
            return
        for cut in pivots:
            rest = left - abs(v - cut) - 1
            traveled = segments[v][cut]
            if rest < 0 or previous & traveled:
                continue
            seen = previous | traveled
            for nxt in vertices(chord_rows[cut] & ~seen):
                extend(nxt, seen, rest, chords - 1)

    extend(root, 0, 15, budget)
    return ends


def trace(n, rule, policy="first", carry=False, cutoff=0, beam=0, far_first=False):
    mask = (1 << n) - 1
    segments = intervals(n)
    stats = Counter()

    @lru_cache(maxsize=100000)
    def blocked(adj, u):
        if rule == "full":
            return path_ends(adj, u, (3, 7, 15))
        short = path_ends(adj, u, (3, 7))
        if rule == "short" or n < 16:
            return short
        return short | chord_ends(adj, u, int(rule), segments)

    def children(adj, u, choices, need):
        groups = []
        for group in reversed(list(combinations(vertices(choices), need))):
            rows = list(adj)
            for j, v in enumerate(group):
                if j and blocked(tuple(rows), u) >> v & 1:
                    break
                rows[v] |= 1 << u
                rows[u] |= 1 << v
            else:
                groups.append(tuple(rows))
        return groups

    @lru_cache(maxsize=100000)
    def summaries(adj, extended=False):
        possibilities = []
        for index, u in enumerate(rotations(adj, None if extended else 100)):
            need = (2 if u == 0 else 3) - count(adj[u])
            if need <= 0:
                continue
            options = mask & ~((1 << u) | adj[u] | blocked(adj, u))
            raw = comb(count(options), need)
            groups = None
            if need == 2 and raw and (policy != "first" or cutoff):
                groups = children(adj, u, options, need)
                score = len(groups)
            else:
                score = raw
            possibility = (score, index, u, need, options, groups)
            if not score:
                return [possibility]
            possibilities.append(possibility)
        if not possibilities and carry and not extended:
            stats["rotation_fallback"] += 1
            return summaries(adj, True)
        if not possibilities:
            raise ValueError(("uncertified endpoint bound", n, adj))
        return sorted(possibilities, key=lambda row: row[0])

    depth = {"first": 0, "groups": 0, "look": 1, "look3": 2, "look4": 3, "look5": 4, "look6": 5, "look7": 6, "look8": 7}[policy]

    @lru_cache(maxsize=100000)
    def forecast(adj, levels):
        rows = summaries(adj)
        if levels == 0 or rows[0][0] == 0:
            return rows[0][0]
        return select(adj, rows, levels)[0]

    @lru_cache(maxsize=100000)
    def shortlist(adj):
        if not beam:
            return summaries(adj)
        scored = []
        for row in summaries(adj):
            raw, index, u, need, allowed, groups = row
            if len(scored) == beam and raw >= scored[-1][0]:
                break
            if groups is None:
                groups = children(adj, u, allowed, need)
            score = len(groups) + sum(summaries(g)[0][0] for g in groups)
            scored.append((score, index, row))
            scored.sort(key=lambda item: (item[0], item[1]))
            del scored[beam:]
        return sorted((row for _, _, row in scored), key=lambda row: row[0])

    def select(adj, rows, levels):
        best = None
        if beam and levels >= 2:
            rows = shortlist(adj)
        for raw, index, u, need, allowed, groups in rows:
            if best is not None and (levels == 0 or raw >= best[0]):
                break
            if groups is None:
                groups = children(adj, u, allowed, need)
            score = len(groups)
            if levels:
                for g in groups:
                    score += forecast(g, levels - 1)
                    if best is not None and score >= best[0]:
                        break
            if best is None or score < best[0]:
                best = (score, index, groups)
        return best

    exact = {}
    floor = {}

    def bounded(adj, limit):
        """Optimize the allowed endpoint tree when it fits in the given budget."""
        if adj in exact:
            size, _, _ = exact[adj]
            return size if size <= limit else None
        if floor.get(adj, 1) > limit:
            return None
        rows = shortlist(adj) if beam else summaries(adj)
        if rows[0][0] == 0:
            exact[adj] = (1, rows[0][1], ())
            return 1
        if rows[0][0] + 1 > limit:
            floor[adj] = rows[0][0] + 1
            return None
        candidates = []
        for raw, index, u, need, allowed, groups in rows:
            if raw + 1 > limit:
                break
            if groups is None:
                groups = children(adj, u, allowed, need)
            bounds = [exact[g][0] if g in exact else max(floor.get(g, 1), 1 + summaries(g)[0][0])
                      for g in groups]
            cost = 1 + sum(bounds)
            if cost <= limit:
                candidates.append((cost, index, groups, bounds))
        best = None
        for cost, index, groups, bounds in sorted(candidates, key=lambda item: item[0]):
            if best is not None and cost >= best[0]:
                break
            budget = limit if best is None else best[0] - 1
            for j in sorted(range(len(groups)), key=lambda j: -bounds[j]):
                size = bounded(groups[j], budget - cost + bounds[j])
                if size is None:
                    break
                cost += size - bounds[j]
            else:
                best = (cost, index, groups)
        if best is not None:
            exact[adj] = best
            return best[0]
        floor[adj] = limit + 1
        return None

    @lru_cache(maxsize=100000)
    def visit(adj):
        if cutoff and bounded(adj, cutoff) is not None:
            _, index, groups = exact[adj]
        else:
            rows = summaries(adj)
            if far_first and adj == base and len(rows) > 1:
                rows = [row for row in rows if row[2] == n - 1]
            _, index, groups = select(adj, rows, 0 if len(rows) == 1 else depth)
        stats["unique"] += 1
        return bytes((65 + index,)) + b"".join(visit(g) for g in groups)

    base = tuple(((1 << i) >> 1) | ((2 << i) & mask) for i in range(n))
    hints = visit(base)
    blocked.cache_clear()
    visit.cache_clear()
    summaries.cache_clear()
    forecast.cache_clear()
    shortlist.cache_clear()
    return hints, stats


def combine(n, directory_list):
    """Minimize the expanded tree over the union of the supplied decisions."""
    mask = (1 << n) - 1
    base = tuple(((1 << i) >> 1) | ((2 << i) & mask) for i in range(n))
    choices = {}

    @lru_cache(maxsize=None)
    def successors(adj, index):
        u = next(u for j, u in enumerate(rotations(adj)) if j == index)
        need = (2 if u == 0 else 3) - count(adj[u])
        if need <= 0:
            raise ValueError(("saturated endpoint", n, u))
        options = mask & ~(adj[u] | (1 << u) | path_ends(adj, u, (3, 7, 15)))
        result = []
        for group in reversed(list(combinations(vertices(options), need))):
            rows = list(adj)
            for i, v in enumerate(group):
                if i and path_ends(rows, u, (3, 7, 15)) >> v & 1:
                    break
                rows[u] |= 1 << v
                rows[v] |= 1 << u
            else:
                result.append(tuple(rows))
        return tuple(result)

    for directory in directory_list:
        data = (directory / f"n{n}.txt").read_bytes()
        def read(adj, pos):
            index = data[pos] - 65
            choices.setdefault(adj, set()).add(index)
            pos += 1
            for g in successors(adj, index):
                pos = read(g, pos)
            return pos
        if read(base, 0) != len(data):
            raise ValueError(("trailing hints", directory, n))

    @lru_cache(maxsize=None)
    def choose(adj):
        def candidate(i):
            return bytes((65 + i,)) + b"".join(choose(g) for g in successors(adj, i))
        return min((candidate(i) for i in choices[adj]), key=lambda b: (len(b), b))

    out = choose(base)
    successors.cache_clear()
    choose.cache_clear()
    return out, {"union_states": len(choices)}


def transcode(n, hints, cheap, optimize_leaves=False):
    """Independently replay with the public pruner; optionally flag cheap nodes.

    A token n+i selects endpoint i with the cheaper pruner. Tokens 0..n-1
    retain their ordinary meaning. A cheap token is used only when the
    complete ordered child list agrees, including the two-edge batches.
    """
    mask = (1 << n) - 1
    segments = intervals(n)
    out = bytearray()
    stats = Counter()

    @lru_cache(maxsize=50000)
    def cheap_block(adj, u):
        out = path_ends(adj, u, (3, 7))
        if cheap == "short" or n < 16:
            return out
        return out | chord_ends(adj, u, int(cheap), segments)

    def successors(adj, u, blocked):
        need = (2 if u == 0 else 3) - count(adj[u])
        if need <= 0:
            raise ValueError(("saturated endpoint", n, u))
        allowed = mask & ~(adj[u] | (1 << u) | blocked(adj, u))
        result = []
        for group in reversed(list(combinations(vertices(allowed), need))):
            rows = list(adj)
            for i, v in enumerate(group):
                if i and blocked(tuple(rows), u) >> v & 1:
                    break
                rows[u] |= 1 << v
                rows[v] |= 1 << u
            else:
                result.append(tuple(rows))
        return result

    def dfs_calls(adj, u, needed):
        max_depth = 3 if n < 8 else 7 if n < 16 else 15
        calls = 0
        hits = 0

        def search(v, used, depth):
            nonlocal calls, hits
            calls += 1
            if depth in (3, 7, 15):
                hits |= needed & (1 << v)
            if depth != max_depth and hits != needed:
                for w in vertices(adj[v] & ~used):
                    search(w, used | (1 << w), depth + 1)

        search(u, 1 << u, 0)
        return calls

    def leaf_score(adj, u, rotation_work):
        need = (2 if u == 0 else 3) - count(adj[u])
        if need <= 0:
            return None
        potential = mask & ~((1 << u) | adj[u])
        blocked = bad_ends(adj, u) & potential
        if count(potential & ~blocked) >= need:
            return None
        calls = dfs_calls(adj, u, blocked)
        return calls + 24 * rotation_work, calls, rotation_work

    def walk(adj):
        pos = len(out)
        index = hints[pos] - 65
        u = endpoint_order(adj)[index]
        public = successors(adj, u, bad_ends)
        if optimize_leaves and not public:
            options = list(rotations(adj, work=True))
            current = leaf_score(adj, u, options[index][1])
            if current is not None:
                best, new_index = current, index
                for k, (v, rotation_work) in enumerate(options):
                    if k == index or 24 * rotation_work >= best[0]:
                        continue
                    score = leaf_score(adj, v, rotation_work)
                    if score is not None and score[0] < best[0]:
                        best, new_index = score, k
                stats["old_dfs_calls"] += current[1]
                stats["new_dfs_calls"] += best[1]
                stats["old_rotation_work"] += current[2]
                stats["new_rotation_work"] += best[2]
                if new_index != index:
                    stats["changed_leaves"] += 1
                    index, u = new_index, options[new_index][0]
        if cheap is not None and index + n < 32 and public == successors(adj, u, cheap_block):
            out.append(65 + n + index)
            stats["cheap"] += 1
        else:
            out.append(65 + index)
        for next_graph in public:
            walk(next_graph)

    base = tuple(((1 << i) >> 1) | ((2 << i) & mask) for i in range(n))
    walk(base)
    if len(out) != len(hints):
        raise ValueError(("unused trailing hints", n, len(hints) - len(out)))
    stats["replayed"] = len(out)
    cheap_block.cache_clear()
    return bytes(out), stats


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orders", nargs="+", type=int)
    parser.add_argument("--rule", choices=("short", "0", "1", "2", "3", "full"), default="full")
    parser.add_argument("--policy", choices=("first", "groups", "look", "look3", "look4", "look5", "look6", "look7", "look8"), default="first")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--far-first", action="store_true", help="fill the far endpoint first on the initial path")
    parser.add_argument("--beam", type=int, default=0, help="shortlist this many endpoints by their two-step cost")
    parser.add_argument("--cutoff", type=int, default=0, help="optimize subtrees up to this many hints")
    parser.add_argument("--rotation-fallback", action="store_true")
    parser.add_argument("--audit-existing", type=Path)
    parser.add_argument("--combine", action="append", type=Path, help="combine full-pruner traces from these directories")
    parser.add_argument("--cheaper-leaves", action="store_true", help="minimize a proxy for targeted DFS and rotation work at closed leaves")
    parser.add_argument("--cheap-hint", choices=("short", "0", "1", "2"))
    args = parser.parse_args()
    for n in args.orders:
        if args.combine:
            hints, stats = combine(n, args.combine)
        elif args.audit_existing:
            hints = (args.audit_existing / f"n{n}.txt").read_bytes()
            hints, stats = transcode(n, hints, args.cheap_hint, args.cheaper_leaves)
        else:
            if args.cheap_hint:
                parser.error("--cheap-hint requires --audit-existing")
            hints, stats = trace(n, args.rule, args.policy, args.rotation_fallback, args.cutoff, args.beam, args.far_first)
        print(n, len(hints), dict(stats), flush=True)
        if args.out:
            args.out.mkdir(parents=True, exist_ok=True)
            (args.out / f"n{n}.txt").write_bytes(hints)
            (args.out / f"n{n}.blocks").write_text(",".join(map(str, pack(hints))))
