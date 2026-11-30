// Exhaust all low-low edge completions of projected high graphs at fixed surplus.
// Input: one row per seed, h e followed by e pairs of high-vertex labels.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <vector>

namespace {
constexpr int capacity = 128;
using Set = std::bitset<capacity>;
using Edge = std::pair<int, int>;

struct Counts {
    std::uint64_t profiles = 0, odd = 0, states = 0, complete = 0;
};

// Orders through 64 use one machine word. Larger orders use a standard
// bitset with exactly the same vertex order and branching decisions.
template <class Word> int pop(Word a) {
    if constexpr (std::is_integral_v<Word>)
        return __builtin_popcountll(a);
    else
        return int(a.count());
}
template <class Word> bool any(Word a) {
    if constexpr (std::is_integral_v<Word>)
        return a != 0;
    else
        return a.any();
}
template <class Word> int first(Word a) {
    if constexpr (std::is_integral_v<Word>)
        return __builtin_ctzll(a);
    else {
        static const Word lower(~std::uint64_t{0});
        auto lo = (a & lower).to_ullong();
        return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((a >> 64).to_ullong());
    }
}
template <class Word> void discard_first(Word &a) {
    if constexpr (std::is_integral_v<Word>)
        a &= a - 1;
    else
        a.reset(first(a));
}

template <class Word> class Search {
    int n;
    Word low = 0;
    std::array<Word, capacity> adj{};
    Counts &counts;
    static Word bit(int v) { return Word(1) << v; }
    void join(int v, int w) {
        adj[v] |= bit(w);
        adj[w] |= bit(v);
    }
    void undo(int v, int w) {
        adj[v] ^= bit(w);
        adj[w] ^= bit(v);
    }
    // Every available next endpoint at depth 3, 7 or 15 would close a
    // forbidden cycle. Clear all such neighbors together in the parent call.
    void remove_paths(int v, int depth, Word seen, Word &options) const {
        Word near = adj[v] & ~seen;
        if (depth == 2 || depth == 6 || depth == 14)
            options &= ~near;
        if (!any(options) || depth == 14)
            return;
        for (; any(near) && any(options); discard_first(near)) {
            int w = first(near);
            remove_paths(w, depth + 1, seen | bit(w), options);
        }
    }
    bool longer(int root, int v, int depth, int goal, Word seen) const {
        if (depth + 1 == goal)
            return any(adj[v] & bit(root));
        for (Word near = adj[v] & ~seen; any(near); discard_first(near)) {
            int w = first(near);
            if (w > root && longer(root, w, depth + 1, goal, seen | bit(w)))
                return true;
        }
        return false;
    }
    using Options = std::array<Word, capacity>;
    // At a branching vertex, equal open neighborhoods give interchangeable
    // low vertices. Keep the first representative for the next chosen neighbor.
    bool batch(int v, int need, Word choices, const Options &parent) {
        if (!need)
            return visit(parent);
        Word tried = 0;
        while (pop(choices) >= need) {
            int w = first(choices);
            discard_first(choices);
            bool equivalent = false;
            for (Word t = tried; any(t); discard_first(t))
                if (adj[first(t)] == adj[w]) {
                    equivalent = true;
                    break;
                }
            if (equivalent)
                continue;
            tried |= bit(w);
            join(v, w);
            Word rest = choices;
            if (need > 1)
                remove_paths(v, 0, bit(v), rest);
            if (batch(v, need - 1, rest, parent))
                return true;
            undo(v, w);
        }
        return false;
    }
    bool visit(const Options &parent) {
        ++counts.states;
        Word free = 0;
        for (Word t = low; any(t); discard_first(t)) {
            int v = first(t);
            if (pop(adj[v]) < 3)
                free |= bit(v);
        }
        if (!any(free)) {
            ++counts.complete;
            for (int goal = 32; goal <= n; goal *= 2)
                for (int root = 0; root + goal <= n; ++root)
                    if (longer(root, root, 0, goal, bit(root)))
                        return false;
            for (int v = 0; v < n; ++v)
                for (Word w = adj[v]; any(w); discard_first(w))
                    if (v < first(w))
                        std::cerr << "edge " << v << ' ' << first(w) << '\n';
            return true;
        }
        // An unavailable edge stays unavailable along every descendant.
        // Only recheck parent options, and only among vertices still deficient.
        Options current = parent;
        int chosen = -1, least = capacity + 1;
        Word done = 0;
        std::array<int, capacity> forced{};
        for (Word t = free; any(t); discard_first(t)) {
            int v = first(t);
            Word before = parent[v] & free & ~bit(v) & ~adj[v];
            Word options = before;
            // For twins, transfer the computed options by their transposition.
            bool copied = false;
            for (Word p = done; any(p); discard_first(p)) {
                int u = first(p);
                if (adj[u] != adj[v])
                    continue;
                options = current[u];
                if (any(options & bit(v))) {
                    options ^= bit(v);
                    options |= bit(u);
                }
                copied = true;
                break;
            }
            if (!copied)
                remove_paths(v, 0, bit(v), options);
            current[v] = options;
            done |= bit(v);
            int slack = pop(options) - (3 - pop(adj[v]));
            if (slack < 0)
                return false;
            // If a target needs every candidate, each incidence is forced.
            // Their demands at another vertex cannot exceed its degree deficit.
            if (slack == 0)
                for (Word q = options; any(q); discard_first(q)) {
                    int w = first(q);
                    if (++forced[w] > 3 - pop(adj[w]))
                        return false;
                }
            if (slack < least) {
                least = slack;
                chosen = v;
            }
        }
        return batch(chosen, 3 - pop(adj[chosen]), current[chosen], current);
    }

  public:
    Search(int high, int lows, const std::vector<Edge> &edges, const std::vector<int> &degree,
           int zero, Counts &counts)
        : n(high + lows), counts(counts) {
        int next = high;
        for (auto [u, v] : edges) {
            join(u, next);
            join(v, next++);
        }
        for (int u = 0; u < high; ++u)
            while (pop(adj[u]) < degree[u])
                join(u, next++);
        if (next + zero != n)
            throw std::runtime_error("invalid profile order");
        for (int v = high; v < n; ++v)
            low |= bit(v);
    }
    bool run() {
        Options initial;
        initial.fill(low);
        return visit(initial);
    }
};

struct Seed {
    int h, e, r;
    std::vector<Edge> edges;
    std::vector<int> degrees;
    int budget;
    Counts counts;
    Seed(const std::string &line, int surplus) : r(surplus) {
        std::istringstream input(line);
        if (!(input >> h >> e) || h < 1 || h > capacity / 3 || e < 0 || e > h * (h - 1) / 2 ||
            3 * h + r <= 40 || 3 * h + r > capacity)
            throw std::runtime_error("unsupported seed order");
        degrees.resize(h);
        std::vector<Set> seen(h);
        for (int k = 0; k < e; ++k) {
            int x, y;
            if (!(input >> x >> y) || x < 0 || x >= y || y >= h || seen[x][y])
                throw std::runtime_error("invalid projection edge");
            seen[x].set(y);
            edges.emplace_back(x, y);
            ++degrees[x];
            ++degrees[y];
        }
        std::string extra;
        if (input >> extra)
            throw std::runtime_error("extra seed fields");
        budget = r - (2 * h - e);
        for (int &d : degrees) {
            d = std::max(4, d);
            budget -= d - 4;
        }
        if (budget < 0)
            throw std::runtime_error("seed exceeds surplus budget");
    }
    bool allocate(int v, int left) {
        if (v == h) {
            ++counts.profiles;
            int degreeSum = 0;
            for (int d : degrees)
                degreeSum += d;
            int lows = 2 * h + r;
            if ((3 * lows - degreeSum) % 2) {
                ++counts.odd;
                return false;
            }
            if (h + lows <= 64)
                return Search<std::uint64_t>(h, lows, edges, degrees, left, counts).run();
            return Search<std::bitset<capacity>>(h, lows, edges, degrees, left, counts).run();
        }
        int base = degrees[v];
        for (int increment = 0; increment <= left; ++increment) {
            degrees[v] = base + increment;
            if (allocate(v + 1, left - increment))
                return true;
        }
        degrees[v] = base;
        return false;
    }
};
} // namespace

int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    try {
        int r = std::stoi(argv[1]);
        std::ifstream input(argv[2]);
        if (!input || r < 0 || r > capacity)
            throw std::runtime_error("invalid input");
        std::string line;
        int index = 0;
        std::cout << "seed\thigh\tedges\tprofiles\todd\tstates\tcomplete\twitness\tprojection\n";
        while (std::getline(input, line)) {
            Seed seed(line, r);
            bool found = seed.allocate(0, seed.budget);
            const Counts &c = seed.counts;
            std::cout << ++index << '\t' << seed.h << '\t' << seed.e << '\t' << c.profiles << '\t'
                      << c.odd << '\t' << c.states << '\t' << c.complete << '\t' << found << '\t'
                      << line << '\n';
            if (found)
                return 1;
        }
        if (input.bad())
            throw std::runtime_error("seed read failed");
        return 0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
