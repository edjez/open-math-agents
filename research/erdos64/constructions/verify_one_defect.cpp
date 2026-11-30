// Check the degree-two and cubic censuses by adding whole neighborhoods.
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>

using Mask = std::uint64_t;

Mask bit(int v) { return Mask{1} << v; }

int take_first(Mask& vertices) {
    const int vertex = __builtin_ctzll(vertices);
    vertices &= vertices - 1;
    return vertex;
}

struct Census {
    const int limit;
    const int root_degree;
    std::array<Mask, 64> neighbors{};
    std::uint64_t states = 0;

    // Collect endpoints of simple paths of length 2, 6 or 14.
    // The caller has already placed the processed vertex in visited.
    void collect_endpoints(int vertex, Mask visited, int depth, Mask targets,
                           Mask& endpoints) const {
        Mask next = neighbors[vertex] & ~visited;
        if (depth == 1 || depth == 5 || depth == 13) endpoints |= next & targets;
        if (depth == 13 || endpoints == targets) return;
        while (next) {
            const int w = take_first(next);
            collect_endpoints(w, visited | bit(w), depth + 1, targets, endpoints);
        }
    }

    Mask forbidden(int from, int omitted, Mask targets) const {
        targets &= ~bit(from);
        Mask endpoints = 0;
        if (targets) collect_endpoints(from, bit(from) | bit(omitted), 0, targets, endpoints);
        return endpoints;
    }

    bool place(int vertex, int order, Mask active, int missing, Mask candidates,
               Mask chosen = 0) {
        if (order + missing <= limit) {
            const int new_order = order + missing;
            const Mask fresh = (bit(new_order) - 1) ^ (bit(order) - 1);
            const Mask added = chosen | fresh;
            neighbors[vertex] |= added;
            Mask next_active = (active | fresh) & ~bit(vertex);
            for (Mask edges = added; edges;) {
                const int w = take_first(edges);
                neighbors[w] |= bit(vertex);
                if (__builtin_popcountll(neighbors[w]) == 3) next_active &= ~bit(w);
            }
            if (visit(new_order, next_active)) return true;
            for (Mask edges = added; edges;) neighbors[take_first(edges)] &= ~bit(vertex);
            neighbors[vertex] &= ~added;
        }
        if (missing == 0) return false;
        while (candidates) {
            const int v = take_first(candidates);
            const Mask compatible = missing > 1
                ? candidates & ~forbidden(v, vertex, candidates)
                : 0;
            if (place(vertex, order, active, missing - 1, compatible, chosen | bit(v)))
                return true;
        }
        return false;
    }

    bool visit(int order, Mask active) {
        ++states;
        if (!active) {
            std::cout << "completed at " << order << '\n';
            for (int i = 0; i < order; ++i)
                for (int j = i + 1; j < order; ++j)
                    if (neighbors[i] & bit(j)) std::cout << i << ' ' << j << '\n';
            return true;
        }

        // Finish a discovered vertex of highest current degree.
        int vertex = -1;
        int degree = -1;
        for (Mask rest = active; rest;) {
            const int v = take_first(rest);
            const int d = __builtin_popcountll(neighbors[v]);
            if (d > degree) {
                vertex = v;
                degree = d;
            }
        }

        const int missing = (vertex == 0 ? root_degree : 3) - degree;
        Mask candidates = active & ~bit(vertex) & ~neighbors[vertex];
        for (Mask old = neighbors[vertex]; old && candidates;) {
            const int w = take_first(old);
            candidates &= ~forbidden(w, vertex, candidates);
        }
        return place(vertex, order, active, missing, candidates);
    }
};

bool read_int(std::string_view input, int& value) {
    const auto result = std::from_chars(input.data(), input.data() + input.size(), value);
    return result.ec == std::errc{} && result.ptr == input.data() + input.size();
}

int main(int argc, char** argv) {
    int limit;
    int root_degree;
    if (argc != 3 || !read_int(argv[1], limit) || !read_int(argv[2], root_degree)
        || limit < 1 || limit > 63 || (root_degree != 2 && root_degree != 3)) {
        std::cerr << "usage: verify_one_defect ORDER ROOT_DEGREE\n";
        return 2;
    }
    Census census{limit, root_degree};
    const bool found = census.visit(1, bit(0));
    std::cout << "limit " << limit << ", root degree " << root_degree
              << ", states " << census.states << ", "
              << (found ? "witness found" : "no witness") << '\n';
    return found ? 1 : 0;
}
