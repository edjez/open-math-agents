// C++17. Read ordinary graph6 records of a single connected-cubic census order.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using Mask = uint32_t;
using Signature = std::array<Mask, 3>;

Mask vertex(int v) { return Mask{1} << v; }

int take_first(Mask& choices) {
    int v = __builtin_ctz(choices);
    choices &= choices - 1;
    return v;
}

struct Graph {
    int order;
    Mask all;
    std::array<Mask, 22> neighbors{};

    Graph(int n, const std::string& record) : order(n), all(vertex(n) - 1) {
        int bits = order * (order - 1) / 2;
        if (record.size() != 1u + (bits + 5) / 6 || record.front() != 63 + order)
            throw std::runtime_error("incorrect graph6 order or record length");
        for (char c : record)
            if (c < 63 || c > 126) throw std::runtime_error("invalid graph6 character");
        if (bits % 6 && ((record.back() - 63) & ((1 << (6 - bits % 6)) - 1)))
            throw std::runtime_error("nonzero graph6 padding");
        int k = 0;
        for (int i = 0; i < order; ++i) {
            for (int j = 0; j < i; ++j, ++k) {
                if ((record[1 + k / 6] - 63) & (32 >> (k % 6))) {
                    neighbors[i] |= vertex(j);
                    neighbors[j] |= vertex(i);
                }
            }
        }
        for (int i = 0; i < order; ++i)
            if (__builtin_popcount(neighbors[i]) != 3)
                throw std::runtime_error("input is not cubic");
        if (reachable(0, all) != all) throw std::runtime_error("disconnected input");
    }

    Mask reachable(int start, Mask allowed) const {
        Mask seen = vertex(start), frontier = seen;
        while (frontier) {
            int v = take_first(frontier);
            Mask added = neighbors[v] & allowed & ~seen;
            frontier |= added;
            seen |= added;
        }
        return seen;
    }

    // Visit simple paths whose first vertex is root. The final vertex must
    // see root. Candidate vertices were restricted to labels above root.
    Mask extend_cycle(int root, int last, Mask available, Mask path, int left) const {
        if (!left) return neighbors[last] & vertex(root) ? path : 0;
        Mask choices = neighbors[last] & available;
        if (left == 1) choices &= neighbors[root];
        while (choices) {
            int next = take_first(choices);
            Mask bit = vertex(next);
            Mask witness = extend_cycle(root, next, available ^ bit, path | bit, left - 1);
            if (witness) return witness;
        }
        return 0;
    }

    Mask forbidden_cycle_avoiding(int deleted) const {
        Mask allowed = all ^ vertex(deleted);
        for (int length : {4, 8, 16}) {
            if (length >= order) break;
            Mask roots = allowed;
            while (__builtin_popcount(roots) >= length) {
                int root = take_first(roots);
                Mask witness = extend_cycle(root, root, roots, vertex(root), length - 1);
                if (witness) return witness;
            }
        }
        return 0;
    }

    Mask transits(int v, int target, Mask available, int length) const {
        if (v == target) return vertex(length + 1); // internal edges plus one
        Mask result = 0, choices = neighbors[v] & available;
        while (choices) {
            int next = take_first(choices);
            result |= transits(next, target, available ^ vertex(next), length + 1);
        }
        return result;
    }

    Signature signature(int deleted) const {
        Mask ports = neighbors[deleted];
        std::array<int, 3> p;
        for (int& v : p) v = take_first(ports);
        Mask allowed = all ^ vertex(deleted);
        return {transits(p[0], p[1], allowed ^ vertex(p[0]), 0),
                transits(p[0], p[2], allowed ^ vertex(p[0]), 0),
                transits(p[1], p[2], allowed ^ vertex(p[1]), 0)};
    }
};

int main(int argc, char** argv) {
    try {
        if (argc != 2) throw std::runtime_error("usage: verify EVEN_ORDER < cubNN.g6");
        int order = std::stoi(argv[1]);
        if (order < 4 || order > 22 || order % 2) throw std::runtime_error("unsupported order");
        uint64_t parents = 0, connected_matches = 0, disconnected_matches = 0;
        std::string record;
        while (std::getline(std::cin, record)) {
            if (!record.empty() && record.back() == '\r') record.pop_back();
            Graph graph(order, record);
            ++parents;
            Mask candidates = graph.all;
            while (candidates) {
                int deleted = __builtin_ctz(candidates);
                Mask witness = graph.forbidden_cycle_avoiding(deleted);
                if (witness) {
                    // Every deletion outside this cycle leaves the cycle intact.
                    candidates &= witness;
                    continue;
                }
                candidates ^= vertex(deleted);
                Mask remaining = graph.all ^ vertex(deleted);
                if (graph.reachable(__builtin_ctz(remaining), remaining) != remaining) {
                    ++disconnected_matches;
                    continue;
                }
                Signature paths = graph.signature(deleted);
                std::cout << "root " << order << ' ' << parents << ' ' << record << ' '
                          << deleted << ' ' << paths[0] << ' ' << paths[1] << ' ' << paths[2] << '\n';
                ++connected_matches;
            }
        }
        if (std::cin.bad()) throw std::runtime_error("graph6 read error");
        std::cout << "total " << order << ' ' << parents << ' ' << connected_matches
                  << ' ' << disconnected_matches << '\n';
    } catch (const std::exception& err) {
        std::cerr << err.what() << '\n';
        return 1;
    }
}
