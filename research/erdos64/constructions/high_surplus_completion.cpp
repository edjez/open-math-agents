// Exhaust all low-low edge completions of projected high graphs at fixed surplus.
// Input: one row per seed, h e followed by e pairs of high-vertex labels.
#include <algorithm>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int capacity = 128;
using Set = std::bitset<capacity>;
using Edge = std::pair<int, int>;

struct Counts {
    std::uint64_t profiles = 0, odd = 0, states = 0, complete = 0;
};

class Search {
    int high, n;
    std::vector<std::vector<int>> adj;
    Counts& counts;

    void join(int v, int w) {
        adj[v].push_back(w);
        adj[w].push_back(v);
    }
    void undo(int v, int w) {
        adj[v].pop_back();
        adj[w].pop_back();
    }

    // Remove targets reached by a simple path of length 2, 6 or 14. A path
    // between two neighbors of the focal vertex closes a cycle of length 4, 8 or 16.
    void remove_paths(int v, int distance, Set& seen, Set& targets) const {
        if (distance == 2 || distance == 6 || distance == 14) targets.reset(v);
        if (distance == 14 || targets.none()) return;
        for (int w : adj[v]) {
            if (seen[w]) continue;
            seen.set(w);
            remove_paths(w, distance+1, seen, targets);
            seen.reset(w);
            if (targets.none()) return;
        }
    }
    void remove_incompatible(int focal, int neighbor, Set& targets) const {
        Set seen;
        seen.set(focal);
        seen.set(neighbor);
        remove_paths(neighbor, 0, seen, targets);
    }
    Set candidates(int v, Set free) const {
        free.reset(v);
        for (int w : adj[v]) free.reset(w);
        for (int w : adj[v]) remove_incompatible(v, w, free);
        return free;
    }

    // Longer dyadic lengths are checked on fully completed graphs. Surplus-7,
    // surplus-8 and surplus-9 results report how often this check is reached.
    bool cycle_from(int root, int v, int length, int goal, Set& seen) const {
        if (length+1 == goal)
            return std::find(adj[v].begin(), adj[v].end(), root) != adj[v].end();
        for (int w : adj[v]) {
            if (w <= root || seen[w]) continue;
            seen.set(w);
            if (cycle_from(root, w, length+1, goal, seen)) return true;
            seen.reset(w);
        }
        return false;
    }
    bool has_long_dyadic() const {
        for (int goal=32; goal<=n; goal*=2) {
            for (int root=0; root+goal<=n; ++root) {
                Set seen; seen.set(root);
                if (cycle_from(root, root, 0, goal, seen)) return true;
            }
        }
        return false;
    }
    bool batch(int v, int need, Set available) {
        if (!need) return visit();
        for (int w=high; w<n; ++w) {
            if (available.count() < unsigned(need)) return false;
            if (!available[w]) continue;
            available.reset(w);
            Set remaining = available;
            if (need > 1) remove_incompatible(v, w, remaining);
            join(v, w);
            if (batch(v, need-1, remaining)) return true;
            undo(v, w);
        }
        return false;
    }
public:
    Search(int high, int low, const std::vector<Edge>& projection,
           const std::vector<int>& degrees, int zero, Counts& counts)
        : high(high), n(high+low), adj(n), counts(counts) {
        int next = high;
        for (auto [x,y] : projection) {
            join(x, next); join(y, next++);
        }
        for (int x=0; x<high; ++x)
            while (int(adj[x].size()) < degrees[x]) join(x, next++);
        if (next + zero != n) throw std::runtime_error("invalid profile order");
    }
    bool visit() {
        ++counts.states;
        Set free;
        for (int v=high; v<n; ++v) if (adj[v].size()<3) free.set(v);
        if (free.none()) {
            ++counts.complete;
            if (has_long_dyadic()) return false;
            for (int v=0; v<n; ++v) for (int w : adj[v])
                if (v<w) std::cerr << "edge " << v << ' ' << w << '\n';
            return true;
        }
        int focus=-1, least=capacity+1;
        Set best;
        for (int v=high; v<n; ++v) {
            if (!free[v]) continue;
            auto eligible = candidates(v, free);
            int need = 3-int(adj[v].size());
            int slack = int(eligible.count())-need;
            if (slack<0) return false;
            if (slack<least) { focus=v; least=slack; best=eligible; }
        }
        return batch(focus,3-int(adj[focus].size()),best);
    }
};

struct Seed {
    int h,e,r;
    std::vector<Edge> edges;
    std::vector<int> degrees;
    int budget;
    Counts counts;
    Seed(const std::string& line, int surplus) : r(surplus) {
        std::istringstream input(line);
        if (!(input >> h >> e) || h<1 || h>capacity/3 || e<0 || e>h*(h-1)/2 || 3*h+r<=40 || 3*h+r>capacity)
            throw std::runtime_error("unsupported seed order");
        degrees.resize(h);
        std::vector<Set> seen(h);
        for (int k=0; k<e; ++k) {
            int x,y;
            if (!(input>>x>>y) || x<0 || x>=y || y>=h || seen[x][y])
                throw std::runtime_error("invalid projection edge");
            seen[x].set(y);
            edges.emplace_back(x,y); ++degrees[x]; ++degrees[y];
        }
        std::string extra;
        if (input>>extra) throw std::runtime_error("extra seed fields");
        budget = r - (2*h-e);
        for (int& d : degrees) { d=std::max(4,d); budget-=d-4; }
        if (budget<0) throw std::runtime_error("seed exceeds surplus budget");
    }
    bool allocate(int v, int left) {
        if (v==h) {
            ++counts.profiles;
            int degreeSum=0;
            for (int d : degrees) degreeSum+=d;
            int lows=2*h+r;
            if ((3*lows-degreeSum)%2) { ++counts.odd; return false; }
            return Search(h,lows,edges,degrees,left,counts).visit();
        }
        int base=degrees[v];
        for (int increment=0; increment<=left; ++increment) {
            degrees[v]=base+increment;
            if (allocate(v+1,left-increment)) return true;
        }
        degrees[v]=base;
        return false;
    }
};
}

int main(int argc,char** argv) {
    if (argc!=3) return 2;
    try {
        int r=std::stoi(argv[1]);
        std::ifstream input(argv[2]);
        if (!input || r<0 || r>capacity) throw std::runtime_error("invalid input");
        std::string line;
        int index=0;
        std::cout << "seed\thigh\tedges\tprofiles\todd\tstates\tcomplete\twitness\tprojection\n";
        while (std::getline(input,line)) {
            Seed seed(line,r);
            bool found=seed.allocate(0,seed.budget);
            const Counts& c=seed.counts;
            std::cout << ++index << '\t' << seed.h << '\t' << seed.e << '\t' << c.profiles
                      << '\t' << c.odd << '\t' << c.states << '\t' << c.complete << '\t' << found << '\t' << line << '\n';
            if (found) return 1;
        }
        if (input.bad()) throw std::runtime_error("seed read failed");
        return 0;
    } catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 2; }
}
