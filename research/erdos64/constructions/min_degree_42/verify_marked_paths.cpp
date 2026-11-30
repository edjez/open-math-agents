// Refute marked-degree graphs by enumerating known Hamiltonian path extensions.
// A completed graph consistent with this search is reported as unresolved.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string_view>
#include <unordered_set>
#include <vector>

using Bits = std::uint64_t;
using Path = std::array<std::uint8_t, 63>;

Bits bit(int i) { return Bits{1} << i; }
int pop(Bits& mask) {
    const int i = __builtin_ctzll(mask);
    mask &= mask - 1;
    return i;
}

struct KeyHash {
    template<std::size_t words>
    std::size_t operator()(const std::array<std::uint64_t, words>& key) const {
        std::uint64_t value = 0x9e3779b97f4a7c15ULL;
        for (std::uint64_t word : key) {
            word ^= word >> 30;
            word *= 0xbf58476d1ce4e5b9ULL;
            word ^= word >> 27;
            value ^= word + 0x9e3779b97f4a7c15ULL + (value << 6) + (value >> 2);
        }
        return value;
    }
};

struct Neighborhood {
    int vertex = -1;
    std::vector<Bits> choices;
    bool reused = false;
    bool long_cycle = false;
};

template<std::size_t words>
struct Census {
    using Key = std::array<std::uint64_t, words>;

    const int n;
    const int cap;
    const Bits labels;
    const bool use_rebase;
    const bool edge_minimal;
    const bool marked;
    const bool also32;
    const bool rotation32;
    const bool defer_seeds;
    std::array<Bits, 63> adjacency{};
    std::array<Bits, 63> proven_pairs{};
    Bits excess = 0;
    Key key{};
    std::unordered_set<Key, KeyHash> closed;
    bool has_pair = false;
    std::uint64_t calls = 0;
    std::uint64_t expanded = 0;
    std::uint64_t rebased = 0;
    std::uint64_t memo = 0;
    std::uint64_t root_pairs = 0;
    std::uint64_t residual = 0;
    std::uint64_t residual_start = 0;
    std::uint64_t longer_prunes = 0;
    std::uint64_t excess_prunes = 0;
    std::uint64_t rotation_prunes = 0;
    std::uint64_t deferrals = 0;
    std::uint64_t work_left = 0;
    bool deferred = false;

    Census(int order, int ambient, bool rebase, bool minimal, bool with_mark, bool with32,
           bool rotated32, bool defer)
        : n(order), cap(ambient), labels(bit(order) - 1), use_rebase(rebase),
          edge_minimal(minimal), marked(with_mark), also32(with32), rotation32(rotated32),
          defer_seeds(defer) {
        for (int i = 0; i + 1 < n; ++i) toggle(i, i + 1);
    }

    void toggle(int u, int v) {
        adjacency[u] ^= bit(v);
        adjacency[v] ^= bit(u);
        if (edge_minimal) {
            excess &= ~(bit(u) | bit(v));
            if (__builtin_popcountll(adjacency[u]) > 3) excess |= bit(u);
            if (__builtin_popcountll(adjacency[v]) > 3) excess |= bit(v);
        }
        const int a = std::max(u, v), b = std::min(u, v);
        const int pos = a * (a - 1) / 2 + b;
        key[pos / 64] ^= std::uint64_t{1} << (pos % 64);
    }

    void toggle_group(int u, Bits group) {
        while (group) toggle(u, pop(group));
    }

    // Return all wanted endpoints reached by one of the specified lengths.
    void path_hits(int u, Bits used, int left, Bits lengths, Bits& wanted) const {
        if (lengths & 1) wanted &= ~bit(u);
        if (!left || !wanted) return;
        Bits edges = adjacency[u] & ~used;
        while (edges && wanted) {
            const int v = pop(edges);
            path_hits(v, used | bit(v), left - 1, lengths >> 1, wanted);
        }
    }

    int deficit(int u) const {
        return (marked && u == 0 ? 2 : 3) - __builtin_popcountll(adjacency[u]);
    }

    Bits can_grow(Bits candidates) const {
        if (marked || excess == 0) return candidates;
        for (Bits rest = candidates; rest;) {
            const int v = pop(rest);
            if ((adjacency[v] & excess) && __builtin_popcountll(adjacency[v]) >= 3)
                candidates &= ~bit(v);
        }
        return candidates;
    }

    static Bits interval(int a, int b) {
        return (bit(std::max(a, b) + 1) - 1) ^ (bit(std::min(a, b)) - 1);
    }

    // Length-30/31 paths are optional pruning evidence. Inspect paths that
    // use the numbered path and at most one of the known chords.
    void long_hits(int start, Bits excluded, int length, Bits& wanted) const {
        if (!also32 || n < 32 || start >= n || !wanted) return;
        auto record = [&](int end, Bits segment, Bits used) {
            if (end >= 0 && end < n && !(segment & used)) wanted &= ~bit(end);
        };
        for (int end : {start - length, start + length})
            if (end >= 0 && end < n) record(end, interval(start, end), excluded);
        for (int a = 0; a < n && wanted; ++a) {
            const int remaining = length - std::abs(start - a) - 1;
            if (remaining < 0) continue;
            const Bits first = interval(start, a);
            if (first & excluded) continue;
            const Bits used = first | excluded;
            const Bits base = (a ? bit(a - 1) : 0) | (a + 1 < n ? bit(a + 1) : 0);
            Bits chords = adjacency[a] & labels & ~(base | used);
            while (chords) {
                const int b = pop(chords);
                for (int end : {b - remaining, b + remaining})
                    if (end >= 0 && end < n) record(end, interval(b, end), used);
            }
        }
    }

    Neighborhood extensions(int u, Bits rotated_block = 0) const {
        Neighborhood result{u, {}};
        Bits candidates = can_grow(labels & ~(adjacency[u] | bit(u) | rotated_block));
        path_hits(u, bit(u), std::min(15, n - 1), bit(3) | bit(7) | bit(15), candidates);
        long_hits(u, 0, 31, candidates);
        if (deficit(u) == 1) {
            while (candidates) result.choices.push_back(bit(pop(candidates)));
        } else {
            while (candidates) {
                const int a = pop(candidates);
                Bits compatible = candidates;
                if (!marked && __builtin_popcountll(adjacency[a]) == 3) {
                    for (Bits adjacent = adjacency[a] & compatible; adjacent;) {
                        const int b = pop(adjacent);
                        if (__builtin_popcountll(adjacency[b]) == 3) compatible &= ~bit(b);
                    }
                }
                // A cycle using both new edges consists of those edges and
                // an old path between their other ends which avoids u.
                if (compatible) {
                    path_hits(a, bit(a) | bit(u), std::min(14, n - 2),
                              bit(2) | bit(6) | bit(14), compatible);
                    long_hits(a, bit(u), 30, compatible);
                }
                while (compatible) result.choices.push_back(bit(a) | bit(pop(compatible)));
            }
        }
        return result;
    }

    static void improve(Neighborhood& best, Neighborhood other) {
        if (best.vertex < 0 || other.choices.size() < best.choices.size()) best = std::move(other);
    }

    // Enumerate genuine spanning paths by prefix rotations. The cap only
    // limits the choice of branching endpoint and never excludes a graph.
    Neighborhood select(bool try_reuse = false) const {
        Path straight{};
        for (int i = 0; i < n; ++i) straight[i] = i;
        std::vector<Path> queue{straight};
        Bits seen_ends = 0;
        Neighborhood best;
        for (std::size_t i = 0; i < queue.size() && i < 100; ++i) {
            Path path = queue[i];
            if (rotation32) {
                for (int j = 0; j + 31 < n; ++j)
                    if (adjacency[path[j]] & bit(path[j + 31]))
                        return Neighborhood{-1, {}, false, true};
            }
            for (int direction = 0; direction < 2; ++direction) {
                const int u = path[0];
                if (try_reuse && match_pair(path)) return Neighborhood{-1, {}, true};
                if (!(seen_ends & bit(u))) {
                    seen_ends |= bit(u);
                    if (deficit(u) > 0) {
                        const Bits rotated_block = rotation32 && n >= 32 ? bit(path[31]) : 0;
                        improve(best, extensions(u, rotated_block));
                        if (best.choices.empty()) return best;
                    }
                }
                for (int j = 2; j < n; ++j) {
                    if (!(adjacency[u] & bit(path[j]))) continue;
                    Path next = path;
                    std::reverse(next.begin(), next.begin() + j);
                    if (next[0] > next[n - 1]) std::reverse(next.begin(), next.begin() + n);
                    if (queue.size() < 100 && std::find(queue.begin(), queue.end(), next) == queue.end())
                        queue.push_back(next);
                }
                std::reverse(path.begin(), path.begin() + n);
            }
        }
        return best;
    }

    bool match_pair(const Path& path) const {
        const int u = path[n - 1];
        Bits neighbors = adjacency[u] & ~bit(path[n - 2]);
        if (!(neighbors & (neighbors - 1))) return false;
        Bits positions = 0;
        for (int i = 0; i < n - 2; ++i)
            if (neighbors & bit(path[i])) positions |= bit(i);
        while (positions) {
            const int a = pop(positions);
            if (proven_pairs[a] & positions) return true;
        }
        return false;
    }

    bool find_rebase(Path& path, int size, Bits used, int& fuel) const {
        if (fuel == 0) return false;
        --fuel;
        if (used == labels) return match_pair(path);
        Bits next = adjacency[path[size - 1]] & ~used;
        while (next && fuel) {
            const int v = pop(next);
            path[size] = v;
            if (find_rebase(path, size + 1, used | bit(v), fuel)) return true;
        }
        return false;
    }

    bool rebase() const {
        Path path{};
        int fuel = 1500;
        if (marked || __builtin_popcountll(adjacency[0]) == 1)
            return find_rebase(path, 1, bit(0), fuel);

        // In the unmarked problem the first label is arbitrary. Prefer
        // starts with degree two, which offer fewer early branches.
        for (int minimum : {2, 3}) {
            for (int u = 0; u < n && fuel; ++u) {
                if (std::min(3, __builtin_popcountll(adjacency[u])) != minimum) continue;
                const int budget = std::min(fuel, 200);
                int local = budget;
                path[0] = u;
                if (find_rebase(path, 1, bit(u), local)) return true;
                fuel -= budget - local;
            }
        }
        return false;
    }

    bool longer_from(int u, Bits used, int size, int& fuel) const {
        if (!fuel) return false;
        --fuel;
        if (size > n) return true;
        Bits neighbors = adjacency[u] & ~used;
        while (neighbors && fuel) {
            const int v = pop(neighbors);
            if (longer_from(v, used | bit(v), size + 1, fuel)) return true;
        }
        return false;
    }

    bool longer_path(int order) const {
        if (order == n) return false;
        for (int u = order - 1; u >= 0; --u) {
            int fuel = 1000;
            if (longer_from(u, bit(u), 1, fuel)) return true;
        }
        return false;
    }

    bool violates_minimality(int mark) const {
        if (!edge_minimal) return false;
        Bits high = excess;
        if (mark >= 0 && __builtin_popcountll(adjacency[mark]) > 2) high |= bit(mark);
        while (high) {
            const int u = pop(high);
            if (adjacency[u] & high) return true;
        }
        if (!marked && __builtin_popcountll(excess) >= 3) {
            Bits neighbors = 0;
            for (Bits rest = excess; rest;) neighbors |= adjacency[pop(rest)];
            while (neighbors) {
                const int u = pop(neighbors);
                // This vertex cannot gain another edge by edge minimality.
                // Removing it would leave its three neighbors of degree >=3.
                if (__builtin_popcountll(adjacency[u]) == 3 && !(adjacency[u] & ~excess))
                    return true;
            }
        }
        return false;
    }

    bool have_work() {
        if (!defer_seeds || work_left == std::numeric_limits<std::uint64_t>::max()) return true;
        if (work_left != 0) {
            --work_left;
            return true;
        }
        deferred = true;
        return false;
    }

    bool fill_residual(int u, int need, int order, int mark, Bits choices) {
        if (need == 0) return residual_visit(order, mark);
        // Every old neighbor omitted from the chosen subset is replaced by
        // one previously unseen vertex, which can receive the next free label.
        if (order + need <= cap) {
            for (int i = order; i < order + need; ++i) toggle(u, i);
            const bool done = residual_visit(order + need, mark);
            for (int i = order; i < order + need; ++i) toggle(u, i);
            if (!done) return false;
        }
        choices = can_grow(choices);
        path_hits(u, bit(u), std::min(15, order - 1), bit(3) | bit(7) | bit(15), choices);
        long_hits(u, 0, 31, choices);
        while (choices) {
            const int v = pop(choices);
            toggle(u, v);
            const bool done = fill_residual(u, need - 1, order, mark, choices);
            toggle(u, v);
            if (!done) return false;
        }
        return true;
    }

    bool residual_visit(int order, int mark) {
        if (!have_work()) return false;
        ++residual;
        if (violates_minimality(mark)) {
            ++excess_prunes;
            return true;
        }
        if (longer_path(order)) {
            ++longer_prunes;
            return true;
        }
        int pick = -1, need = 0;
        Bits available = 0;
        int best = 1000;
        for (int u = 0; u < order; ++u) {
            const int missing = (u == mark ? 2 : 3) - __builtin_popcountll(adjacency[u]);
            if (missing <= 0) continue;
            Bits choices = can_grow((bit(order) - 1) & ~(adjacency[u] | bit(u)));
            path_hits(u, bit(u), std::min(15, order - 1), bit(3) | bit(7) | bit(15), choices);
            long_hits(u, 0, 31, choices);
            const int count = __builtin_popcountll(choices) + (cap - order);
            const int score = count - missing;
            if (score < best) {
                pick = u;
                need = missing;
                available = choices;
                best = score;
            }
        }
        if (pick < 0) {
            std::cout << "unresolved graph at order " << order << " with mark " << mark << '\n';
            for (int u = 0; u < order; ++u)
                for (int v = u + 1; v < order; ++v)
                    if (adjacency[u] & bit(v)) std::cout << u << ' ' << v << '\n';
            return false;
        }
        // When the actual distinguished vertex still needs a third edge,
        // the first branch records its allowance instead. Until then no
        // special label needs to be assigned to a newly discovered vertex.
        if (marked && mark < 0 && !fill_residual(pick, need - 1, order, pick, available)) return false;
        return fill_residual(pick, need, order, mark, available);
    }

    void remember_closed() {
        // Memoization is optional. Bound its memory independently of the order.
        if (closed.size() < 1000000) closed.insert(key);
    }

    bool visit() {
        if (!have_work()) return false;
        ++calls;
        if (violates_minimality(-1)) {
            ++excess_prunes;
            return true;
        }
        if (closed.count(key)) {
            ++memo;
            return true;
        }
        const bool can_rebase = use_rebase && has_pair;
        if (marked && can_rebase && rebase()) {
            ++rebased;
            remember_closed();
            return true;
        }
        const Neighborhood step = select(!marked && can_rebase);
        if (step.long_cycle) {
            ++rotation_prunes;
            remember_closed();
            return true;
        }
        if (step.reused ||
            (!marked && can_rebase && (step.vertex < 0 || !step.choices.empty()) && rebase())) {
            ++rebased;
            remember_closed();
            return true;
        }
        ++expanded;
        if (step.vertex < 0) {
            ++residual_start;
            if (!residual_visit(n, -1)) return false;
            remember_closed();
            return true;
        }
        for (Bits group : step.choices) {
            toggle_group(step.vertex, group);
            const bool ruled_out = visit();
            toggle_group(step.vertex, group);
            if (!ruled_out) return false;
        }
        remember_closed();
        return true;
    }

    bool run() {
        if (n == 1) {
            work_left = 1;
            return visit();
        }
        const int endpoint = n - 1;
        const auto first = extensions(endpoint);
        // Process simpler seeds first so they can be reused by later searches.
        std::vector<std::pair<std::size_t, Bits>> ranks;
        for (Bits group : first.choices) {
            toggle_group(endpoint, group);
            const Neighborhood next = select();
            const auto score = next.long_cycle ? std::size_t{0}
                : next.vertex < 0 ? std::size_t{1000} : next.choices.size();
            ranks.emplace_back(score, group);
            toggle_group(endpoint, group);
        }
        std::stable_sort(ranks.begin(), ranks.end(), [](const auto& a, const auto& b) {
            return a.first < b.first;
        });
        const auto total = ranks.size();
        constexpr auto max_budget = std::numeric_limits<std::uint64_t>::max();
        std::uint64_t budget = n >= 38 ? 256 : 4096;
        while (!ranks.empty()) {
            std::vector<std::pair<std::size_t, Bits>> pending;
            for (auto [score, group] : ranks) {
                deferred = false;
                work_left = budget;
                toggle_group(endpoint, group);
                const bool ruled_out = visit();
                toggle_group(endpoint, group);
                if (deferred) {
                    ++deferrals;
                    pending.emplace_back(score, group);
                    continue;
                }
                if (!ruled_out) return false;
                ++root_pairs;
                if (!marked && root_pairs % 32 == 0)
                    std::cerr << "path " << n << ": refuted " << root_pairs << " of "
                              << total << " pairs, " << calls << " calls\n";
                Bits pair = group;
                const int first_end = pop(pair);
                proven_pairs[first_end] |= pair;
                has_pair = true;
            }
            ranks = std::move(pending);
            budget = budget > max_budget / 4 ? max_budget : budget * 4;
        }
        return true;
    }
};

bool read_order(std::string_view arg, int& n) {
    const auto parsed = std::from_chars(arg.data(), arg.data() + arg.size(), n);
    return parsed.ec == std::errc{} && parsed.ptr == arg.data() + arg.size() && n >= 1 && n <= 63;
}

template<std::size_t words>
bool run_case(int n, int cap, bool use_rebase, bool edge_minimal, bool marked, bool also32,
              bool rotation32, bool defer_seeds) {
    Census<words> census(n, cap, use_rebase, edge_minimal, marked, also32, rotation32, defer_seeds);
    const bool ok = census.run();
    std::cout << "path " << n << ", ambient " << cap << ": " << (ok ? "ruled out" : "unresolved")
              << ", pairs " << census.root_pairs << ", calls " << census.calls
              << ", expanded " << census.expanded << ", memo " << census.memo
              << ", rebases " << census.rebased << ", stored " << census.closed.size()
              << ", residual roots " << census.residual_start << ", residual states " << census.residual
              << ", longer-path prunes " << census.longer_prunes;
    if (edge_minimal) std::cout << ", excess prunes " << census.excess_prunes;
    if (rotation32) std::cout << ", rotation C32 prunes " << census.rotation_prunes;
    if (defer_seeds) std::cout << ", pair deferrals " << census.deferrals;
    std::cout << std::endl;
    return ok;
}

int degree_paths_main(int argc, char** argv, bool marked) {
    bool use_rebase = true;
    bool edge_minimal = !marked;
    bool also32 = false;
    bool rotation32 = false;
    bool defer_seeds = false;
    int ambient = 0;
    int start = 1;
    while (start < argc) {
        const std::string_view option(argv[start]);
        if (option == "--no-rebase") {
            use_rebase = false;
            ++start;
        } else if (option == "--edge-minimal") {
            edge_minimal = true;
            ++start;
        } else if (option == "--also-32" && !marked) {
            also32 = true;
            ++start;
        } else if (option == "--rotation32" && !marked) {
            also32 = true;
            rotation32 = true;
            ++start;
        } else if (option == "--defer-seeds" && !marked) {
            defer_seeds = true;
            ++start;
        } else if (option == "--ambient") {
            if (++start == argc || !read_order(argv[start], ambient)) return 2;
            ++start;
        } else {
            break;
        }
    }
    if (start == argc) {
        std::cerr << "usage: " << argv[0] << " [--no-rebase] [--edge-minimal]";
        if (!marked) std::cerr << " [--also-32] [--rotation32] [--defer-seeds]";
        std::cerr << " [--ambient CAP] PATH_ORDER...\n";
        return 2;
    }
    for (int i = start; i < argc; ++i) {
        int n = 0;
        if (!read_order(argv[i], n) || (ambient && ambient < n)) return 2;
        const int cap = ambient ? ambient : n;
        const bool ok = cap <= 32 ? run_case<8>(n, cap, use_rebase, edge_minimal, marked, also32, rotation32, defer_seeds)
            : cap <= 40 ? run_case<13>(n, cap, use_rebase, edge_minimal, marked, also32, rotation32, defer_seeds)
            : cap <= 48 ? run_case<18>(n, cap, use_rebase, edge_minimal, marked, also32, rotation32, defer_seeds)
            : cap <= 56 ? run_case<25>(n, cap, use_rebase, edge_minimal, marked, also32, rotation32, defer_seeds)
            : run_case<31>(n, cap, use_rebase, edge_minimal, marked, also32, rotation32, defer_seeds);
        if (!ok) return 1;
    }
    return 0;
}

#ifndef ERDOS64_DEGREE_PATHS_NO_MAIN
int main(int argc, char** argv) { return degree_paths_main(argc, argv, true); }
#endif
