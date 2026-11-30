// Enumerate connected simple graphs on at most the order cap with one
// distinguished vertex of degree two or three and all others cubic. Count search
// nodes by processed prefix and stop if a completed graph avoids 4, 8, 16.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>

using Bits = std::uint64_t;

struct Search {
    int limit;
    int root_degree;
    std::array<Bits, 64> adjacent{};
    std::array<std::uint64_t, 64> prefixes{};
    bool found = false;

    int degree(int v) const { return __builtin_popcountll(adjacent[v]); }

    void toggle(int u, int v) {
        adjacent[u] ^= Bits{1} << v;
        adjacent[v] ^= Bits{1} << u;
    }

    // Return true exactly when the additional edge would close a forbidden cycle.
    bool forbidden_path(int u, int end, Bits used, int length) const {
        if (u == end) return length == 3 || length == 7 || length == 15;
        if (length == 15) return false;
        Bits choices = adjacent[u] & ~used;
        while (choices) {
            int v = __builtin_ctzll(choices);
            choices &= choices - 1;
            if (forbidden_path(v, end, used | (Bits{1} << v), length + 1)) return true;
        }
        return false;
    }

    void fill(int u, int order, int remaining, int next) {
        if (found) return;
        // Any neighbors not chosen from the old frontier can be assigned
        // consecutive fresh labels, in any order, by relabeling a completion.
        if (order + remaining <= limit) {
            for (int v = order; v < order + remaining; ++v) toggle(u, v);
            visit(u + 1, order + remaining);
            for (int v = order; v < order + remaining; ++v) toggle(u, v);
        }
        if (!remaining) return;
        for (int v = next; v < order; ++v) {
            if (degree(v) == 3 || (adjacent[u] & (Bits{1} << v))) continue;
            if (forbidden_path(u, v, Bits{1} << u, 0)) continue;
            toggle(u, v);
            fill(u, order, remaining - 1, v + 1);
            toggle(u, v);
        }
    }

    void visit(int u, int order) {
        if (found) return;
        ++prefixes[u];
        if (u == order) {
            found = true;
            std::cout << "completed at " << order << '\n';
            for (int i = 0; i < order; ++i)
                for (int j = i + 1; j < order; ++j)
                    if (adjacent[i] & (Bits{1} << j)) std::cout << i << ' ' << j << '\n';
            return;
        }
        int target = u == 0 ? root_degree : 3;
        fill(u, order, target - degree(u), u + 1);
    }
};

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    int limit = std::atoi(argv[1]);
    int root_degree = std::atoi(argv[2]);
    if (limit < 1 || limit > 63 || (root_degree != 2 && root_degree != 3)) return 2;
    Search search{limit, root_degree};
    search.visit(0, 1);
    for (int i = 0; i <= limit; ++i)
        if (search.prefixes[i]) std::cout << i << ' ' << search.prefixes[i] << '\n';
    return search.found ? 1 : 0;
}
