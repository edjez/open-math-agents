// Search connected graphs with a root of degree exactly two and minimum
// degree three elsewhere. Bound the sum of ordinary degrees above three.
// A first complete graph avoiding 4-, 8-, and 16-cycles is printed.
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>

using Bits = std::uint32_t;
constexpr Bits bit(int v) { return Bits{1} << v; }
constexpr int target(int v) { return v == 0 ? 2 : 3; }

struct Search {
    int cap;
    int max_excess;
    std::array<Bits, 32> adj{};
    std::array<int, 32> deg{};
    std::array<std::uint64_t, 33> nodes{};

    void edge(int u, int v, int change) {
        adj[u] ^= bit(v);
        adj[v] ^= bit(u);
        deg[u] += change;
        deg[v] += change;
    }

    // Gather endpoints of simple paths of lengths 3, 7 and 15. A new
    // edge from the starting vertex to any such endpoint closes a cycle.
    void paths(int v, Bits visited, int distance, Bits &ends) const {
        if (distance == 3 || distance == 7 || distance == 15) ends |= bit(v);
        if (distance == 15) return;
        for (Bits next = adj[v] & ~visited; next; next &= next - 1) {
            int w = __builtin_ctz(next);
            paths(w, visited | bit(w), distance + 1, ends);
        }
    }

    // In an edge-minimal witness no two vertices strictly exceeding
    // their targets are adjacent. Deleting such an edge, then keeping
    // the root component, preserves all lower bounds.
    bool can_grow(int v, Bits above) const {
        if (v == 0 && deg[v] == 2) return false;
        return deg[v] < target(v) || !(adj[v] & above);
    }

    bool fill(int u, int order, int need, Bits old, Bits above, int excess) {
        if (order + need <= cap) {
            for (int i = order; i < order + need; ++i) edge(u, i, 1);
            if (visit(u + 1, order + need, above, excess)) return true;
            for (int i = order; i < order + need; ++i) edge(u, i, -1);
        }
        if (!need || !old) return false;
        Bits forbidden = 0;
        paths(u, bit(u), 0, forbidden);
        old &= ~forbidden;
        while (old) {
            int v = __builtin_ctz(old);
            old &= old - 1;
            if (!can_grow(v, above)) continue;
            int new_excess = excess + int(deg[v] >= target(v));
            if (new_excess > max_excess) continue;
            Bits new_above = above;
            if (deg[v] >= target(v)) new_above |= bit(v);
            edge(u, v, 1);
            if (fill(u, order, need - 1, old, new_above, new_excess)) return true;
            edge(u, v, -1);
        }
        return false;
    }

    bool visit(int u, int order, Bits above, int excess) {
        ++nodes[u];
        if (u == order) {
            std::cout << "witness order " << order << '\n';
            for (int i = 0; i < order; ++i)
                for (int j = i + 1; j < order; ++j)
                    if (adj[i] & bit(j)) std::cout << i << ' ' << j << '\n';
            return true;
        }
        int need = target(u) - deg[u];
        if (need <= 0) return visit(u + 1, order, above, excess);
        return fill(u, order, need, (bit(order) - 1) & ~adj[u] & ~bit(u), above, excess);
    }
};

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    int cap = 0;
    std::string_view arg(argv[1]);
    auto parsed = std::from_chars(arg.begin(), arg.end(), cap);
    if (parsed.ec != std::errc{} || parsed.ptr != arg.end() || cap < 1 || cap > 31) return 2;
    int excess = 0;
    std::string_view bound(argv[2]);
    auto limit = std::from_chars(bound.begin(), bound.end(), excess);
    if (limit.ec != std::errc{} || limit.ptr != bound.end() || excess < 0) return 2;
    Search search{cap, excess};
    bool found = search.visit(0, 1, 0, 0);
    for (int i = 0; i <= cap; ++i)
        if (search.nodes[i]) std::cout << i << ' ' << search.nodes[i] << '\n';
    return found ? 1 : 0;
}
