// Search for a graph with at most two vertices of degree two and all other
// degrees at least three, avoiding cycles of length four, eight and sixteen.
// The two modes choose the second possible degree-two vertex differently.
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>

using Bits = std::uint32_t;
constexpr Bits bit(int v) { return Bits{1} << v; }


struct Search {
    int cap;
    bool dynamic;
    int second;
    int target(int v) const { return v == 0 || v == second ? 2 : 3; }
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
    // their targets are adjacent. Deletion of that edge would preserve
    // all individual degree bounds, even if it disconnects the graph.
    bool can_grow(int v, Bits above) const {
        return deg[v] < target(v) || !(adj[v] & above);
    }

    bool fill(int u, int order, int need, Bits old, Bits above) {
        if (order + need <= cap) {
            for (int i = order; i < order + need; ++i) edge(u, i, 1);
            if (visit(u + 1, order + need, above)) return true;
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
            Bits new_above = above;
            if (deg[v] >= target(v)) new_above |= bit(v);
            edge(u, v, 1);
            if (fill(u, order, need - 1, old, new_above)) return true;
            edge(u, v, -1);
        }
        return false;
    }

    bool visit(int u, int order, Bits above) {
        ++nodes[u];
        if (u == order) {
            std::cout << "witness order " << order << '\n';
            for (int i = 0; i < order; ++i)
                for (int j = i + 1; j < order; ++j)
                    if (adj[i] & bit(j)) std::cout << i << ' ' << j << '\n';
            return true;
        }
        // The current vertex may have final degree two. Keep that branch
        // as well as the ordinary target-three branch.
        if (dynamic && u > 0 && second < 0 && deg[u] <= 2) {
            second = u;
            int shortfall = 2 - deg[u];
            bool found = !shortfall ? visit(u + 1, order, above) :
                fill(u, order, shortfall, (bit(order) - 1) & ~adj[u] & ~bit(u), above);
            second = -1;
            if (found) return true;
        }
        int need = target(u) - deg[u];
        if (need <= 0) return visit(u + 1, order, above);
        return fill(u, order, need, (bit(order) - 1) & ~adj[u] & ~bit(u), above);
    }
};

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    int cap = 0;
    std::string_view arg(argv[1]);
    auto parsed = std::from_chars(arg.begin(), arg.end(), cap);
    if (parsed.ec != std::errc{} || parsed.ptr != arg.end() || cap < 3 || cap > 31) return 2;
    std::string_view mode(argv[2]);
    if (mode != "fixed" && mode != "dynamic") return 2;
    bool dynamic = mode == "dynamic";
    Search search{cap, dynamic, dynamic ? -1 : 1};
    bool found = search.visit(0, dynamic ? 1 : 2, 0);
    for (int i = 0; i <= cap; ++i)
        if (search.nodes[i]) std::cout << i << ' ' << search.nodes[i] << '\n';
    return found ? 1 : 0;
}
