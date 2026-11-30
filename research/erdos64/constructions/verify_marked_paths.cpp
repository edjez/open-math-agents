// Refute marked-degree graphs by enumerating known Hamiltonian path extensions.
// A completed graph consistent with this search is reported as unresolved.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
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
};

template<std::size_t words>
struct Census {
    using Key = std::array<std::uint64_t, words>;

    const int n;
    const int cap;
    const Bits labels;
    const bool use_rebase;
    const bool edge_minimal;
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

    Census(int order, int ambient, bool rebase, bool minimal)
        : n(order), cap(ambient), labels(bit(order) - 1), use_rebase(rebase),
          edge_minimal(minimal) {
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
        return (u == 0 ? 2 : 3) - __builtin_popcountll(adjacency[u]);
    }

    Neighborhood extensions(int u) const {
        Neighborhood result{u, {}};
        Bits candidates = labels & ~(adjacency[u] | bit(u));
        path_hits(u, bit(u), std::min(15, n - 1), bit(3) | bit(7) | bit(15), candidates);
        if (deficit(u) == 1) {
            while (candidates) result.choices.push_back(bit(pop(candidates)));
        } else {
            while (candidates) {
                const int a = pop(candidates);
                Bits compatible = candidates;
                // A cycle using both new edges consists of those edges and
                // an old path between their other ends which avoids u.
                if (compatible) {
                    path_hits(a, bit(a) | bit(u), std::min(14, n - 2),
                              bit(2) | bit(6) | bit(14), compatible);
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
    Neighborhood select() const {
        Path straight{};
        for (int i = 0; i < n; ++i) straight[i] = i;
        std::vector<Path> queue{straight};
        Bits seen_ends = 0;
        Neighborhood best;
        for (std::size_t i = 0; i < queue.size() && i < 100; ++i) {
            Path path = queue[i];
            for (int direction = 0; direction < 2; ++direction) {
                const int u = path[0];
                if (!(seen_ends & bit(u))) {
                    seen_ends |= bit(u);
                    if (deficit(u) > 0) {
                        improve(best, extensions(u));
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
        path_hits(u, bit(u), std::min(15, order - 1), bit(3) | bit(7) | bit(15), choices);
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
            Bits choices = (bit(order) - 1) & ~(adjacency[u] | bit(u));
            path_hits(u, bit(u), std::min(15, order - 1), bit(3) | bit(7) | bit(15), choices);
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
        if (mark < 0 && !fill_residual(pick, need - 1, order, pick, available)) return false;
        return fill_residual(pick, need, order, mark, available);
    }

    void remember_closed() {
        // Memoization is optional. Bound its memory independently of the order.
        if (closed.size() < 1000000) closed.insert(key);
    }

    bool visit() {
        ++calls;
        if (violates_minimality(-1)) {
            ++excess_prunes;
            return true;
        }
        if (closed.count(key)) {
            ++memo;
            return true;
        }
        if (use_rebase && has_pair) {
            int fuel = 1500;
            Path path{};
            if (find_rebase(path, 1, bit(0), fuel)) {
                ++rebased;
                remember_closed();
                return true;
            }
        }
        ++expanded;
        const Neighborhood step = select();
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
        if (n == 1) return visit();
        const int endpoint = n - 1;
        const auto first = extensions(endpoint);
        // Process simpler seeds first so they can be reused by later searches.
        std::vector<std::pair<std::size_t, Bits>> ranks;
        for (Bits group : first.choices) {
            toggle_group(endpoint, group);
            const Neighborhood next = select();
            const auto score = next.vertex < 0 ? std::size_t{1000} : next.choices.size();
            ranks.emplace_back(score, group);
            toggle_group(endpoint, group);
        }
        std::stable_sort(ranks.begin(), ranks.end(), [](const auto& a, const auto& b) {
            return a.first < b.first;
        });
        for (auto [score, group] : ranks) {
            toggle_group(endpoint, group);
            const bool ruled_out = visit();
            toggle_group(endpoint, group);
            if (!ruled_out) return false;
            ++root_pairs;
            Bits pair = group;
            const int first_end = pop(pair);
            proven_pairs[first_end] |= pair;
            has_pair = true;
        }
        return true;
    }
};

bool read_order(std::string_view arg, int& n) {
    const auto parsed = std::from_chars(arg.data(), arg.data() + arg.size(), n);
    return parsed.ec == std::errc{} && parsed.ptr == arg.data() + arg.size() && n >= 1 && n <= 63;
}

template<std::size_t words>
bool run_case(int n, int cap, bool use_rebase, bool edge_minimal) {
    Census<words> census(n, cap, use_rebase, edge_minimal);
    const bool ok = census.run();
    std::cout << "path " << n << ", ambient " << cap << ": " << (ok ? "ruled out" : "unresolved")
              << ", pairs " << census.root_pairs << ", calls " << census.calls
              << ", expanded " << census.expanded << ", memo " << census.memo
              << ", rebases " << census.rebased << ", stored " << census.closed.size()
              << ", residual roots " << census.residual_start << ", residual states " << census.residual
              << ", longer-path prunes " << census.longer_prunes;
    if (edge_minimal) std::cout << ", excess prunes " << census.excess_prunes;
    std::cout << std::endl;
    return ok;
}

int main(int argc, char** argv) {
    bool use_rebase = true;
    bool edge_minimal = false;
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
        } else if (option == "--ambient") {
            if (++start == argc || !read_order(argv[start], ambient)) return 2;
            ++start;
        } else {
            break;
        }
    }
    if (start == argc) {
        std::cerr << "usage: verify_marked_paths [--no-rebase] [--edge-minimal] [--ambient CAP] PATH_ORDER...\n";
        return 2;
    }
    for (int i = start; i < argc; ++i) {
        int n = 0;
        if (!read_order(argv[i], n) || (ambient && ambient < n)) return 2;
        const int cap = ambient ? ambient : n;
        const bool ok = cap <= 32 ? run_case<8>(n, cap, use_rebase, edge_minimal)
            : cap <= 40 ? run_case<13>(n, cap, use_rebase, edge_minimal)
            : cap <= 48 ? run_case<18>(n, cap, use_rebase, edge_minimal)
            : cap <= 56 ? run_case<25>(n, cap, use_rebase, edge_minimal)
            : run_case<31>(n, cap, use_rebase, edge_minimal);
        if (!ok) return 1;
    }
}
