// Complete a fixed high-vertex projection with all admissible cubic components.
// Input per line: host order, triple cap, pentagon cap, bipartite-pair flag,
// high-vertex count, projection edge count, followed by the endpoint pairs.
// Output: witness flag, number of shape-prefix nodes, search calls, component
// calls, and the input. A complete surviving graph is printed to stderr.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using Bits = std::uint64_t;
using Incidences = std::array<unsigned char, 16>;
Bits bit(int i) { return Bits(1) << i; }
int population(Bits a) { return __builtin_popcountll(a); }
int leastBit(Bits a) { return __builtin_ctzll(a); }
struct ShapeNode {
  std::map<int, int> next;
  bool final = false;
};
struct Completion {
  int highCount = 0, edgeCount = 0, zeroCount = 0, order = 0, tripleBound = 0,
      pentagonBound = 0, bipartitePairs = 0, portCount = 0;
  std::array<Bits, 64> adjacency{};
  std::vector<std::pair<int, int>> edges;
  std::vector<Incidences> witnesses;
  std::vector<ShapeNode> trie{ShapeNode{}};
  std::vector<int> parts, cycles;
  std::uint64_t calls = 0, componentCalls = 0;
  void toggleEdge(int a, int b) {
    adjacency[a] ^= bit(b);
    adjacency[b] ^= bit(a);
  }
  // Remove labels reachable by a simple path of length 2, 6, 14 plus parity.
  // Adding a new two-edge segment uses parity zero. Closing a single edge uses
  // one.
  void removeForbiddenEndpoints(int v, Bits used, int depth, Bits &possible,
                                int parity, int limit) const {
    if (!possible)
      return;
    Bits neighbors = adjacency[v] & ~used;
    int d = depth + 1 - parity;
    if (d == 2 || d == 6 || d == 14)
      possible &= ~neighbors;
    if (depth + 1 == limit)
      return;
    while (neighbors && possible) {
      int a = leastBit(neighbors);
      neighbors &= neighbors - 1;
      removeForbiddenEndpoints(a, used | bit(a), depth + 1, possible, parity,
                               limit);
    }
  }
  Bits allowedEndpoints(int v, Bits possible, int parity) const {
    if (!possible)
      return 0;
    removeForbiddenEndpoints(v, bit(v), 0, possible, parity, 6 + parity);
    if (possible)
      removeForbiddenEndpoints(v, bit(v), 0, possible, parity, 14 + parity);
    return possible;
  }
  // Unassigned vertices are all L1, each contributing a single future high
  // incidence. An isolated completed cubic component needs a high vertex with
  // at most two neighbors outside it. Once only one such high remains, reserve
  // its capacity.
  Bits availableLabels(int next) const {
    Bits result = bit(highCount) - 1, missing = 0;
    int need = 0;
    for (int a = 0; a < highCount; ++a)
      if (population(adjacency[a]) < 4) {
        missing |= bit(a);
        need += 4 - population(adjacency[a]);
      }
    int remaining = order - next;
    if (need > remaining)
      return 0;
    if (need == remaining)
      result &= missing;
    for (auto &incidences : witnesses) {
      Bits choices = 0;
      int last = -1;
      for (int a = 0; a < highCount; ++a)
        if (incidences[a] >= 2 &&
            population(adjacency[a]) <= incidences[a] + 2) {
          choices |= bit(a);
          last = a;
        }
      if (!choices)
        return 0;
      if (population(choices) == 1 &&
          population(adjacency[last]) == incidences[last] + 2)
        result &= ~choices;
    }
    return result;
  }
  // At these host orders the only remaining forbidden length is 32.
  bool has32(int start, int v, int used, Bits visited) const {
    if (used == 32)
      return (adjacency[v] & bit(start)) != 0;
    Bits next = adjacency[v] & ~visited & ~(bit(start + 1) - 1);
    while (next) {
      int a = leastBit(next);
      next &= next - 1;
      if (has32(start, a, used + 1, visited | bit(a)))
        return true;
    }
    return false;
  }
  // Each L2 has a single terminal. The three optional L0 terminals denote one
  // vertex.
  int terminalVertex(int slot) const {
    return highCount + std::min(slot, edgeCount);
  }
  void countTerminal(int slot, Incidences &incidences) const {
    if (slot < edgeCount) {
      auto [a, b] = edges[slot];
      ++incidences[a];
      ++incidences[b];
    }
  }
  // Append a path of L1 interiors or a pure L1 cycle. Every new low vertex
  // chooses its single high neighbor; the adjacency arrays describe the actual
  // host.
  bool component(int child, int code, int left, int right, int v, int size,
                 int leftToAdd, Bits unpaired, Incidences &incidences,
                 int firstNew, int smallest) {
    ++componentCalls;
    bool cyclic = code >= 100;
    bool freeComponent =
        cyclic ? edgeCount > 0
               : left < edgeCount && right < edgeCount && edgeCount > 2;
    // A high witness loses at least two neighbors on deleting this component.
    // Newly placed high edges increase its total and inside counts together.
    // An existing outside incidence can therefore never return inside.
    Bits candidates = 0;
    if (freeComponent) {
      for (int a = 0; a < highCount; ++a) {
        if (incidences[a] + leftToAdd >= 2 &&
            population(adjacency[a]) <= incidences[a] + 2)
          candidates |= bit(a);
      }
      if (!candidates)
        return false;
    }
    if (!leftToAdd) {
      int w = cyclic ? firstNew : terminalVertex(right);
      if (v == w || (adjacency[v] & bit(w)) || !allowedEndpoints(v, bit(w), 1))
        return false;
      toggleEdge(v, w);
      if (freeComponent)
        witnesses.push_back(incidences);
      bool ok = completeShape(child, unpaired, size, code, left);
      if (freeComponent)
        witnesses.pop_back();
      if (!ok)
        toggleEdge(v, w);
      return ok;
    }
    Bits choices = availableLabels(size);
    if (population(candidates) == 1 &&
        incidences[leastBit(candidates)] + leftToAdd == 2)
      choices &= candidates;
    if (cyclic && smallest >= 0)
      choices &= ~(bit(smallest) - 1);
    if (v >= 0)
      choices = allowedEndpoints(v, choices, 0);
    for (; choices; choices &= choices - 1) {
      int a = leastBit(choices);
      toggleEdge(size, a);
      if (v >= 0)
        toggleEdge(v, size);
      ++incidences[a];
      if (component(child, code, left, right, size, size + 1, leftToAdd - 1,
                    unpaired, incidences, firstNew,
                    smallest < 0 ? a : smallest))
        return true;
      --incidences[a];
      if (v >= 0)
        toggleEdge(v, size);
      toggleEdge(size, a);
    }
    return false;
  }
  bool completeShape(int node, Bits unpaired, int size, int lastCode,
                     int lastLeft) {
    ++calls;
    if (trie[node].final) {
      if (unpaired || size != order)
        throw std::logic_error("incomplete shape");
      for (int a = 0; a < highCount; ++a)
        if (population(adjacency[a]) < 4)
          return false;
      for (int i = 0; i + 32 <= size; ++i)
        if (has32(i, i, 1, bit(i)))
          return false;
      std::cerr << "candidate order " << size << " edges";
      for (int i = 0; i < size; ++i)
        for (Bits nb = adjacency[i] & ~(bit(i + 1) - 1); nb; nb &= nb - 1)
          std::cerr << " " << i << "," << leastBit(nb);
      std::cerr << std::endl;
      return true;
    }
    for (auto [code, child] : trie[node].next) {
      if (code >= 100) {
        Incidences incidences{};
        if (component(child, code, -1, -1, -1, size, code - 100, unpaired,
                      incidences, size, -1))
          return true;
        continue;
      }
      // Equal-length paths are sorted by their smaller terminal. Terminals
      // skipped here must belong to later paths of a different length.
      int consecutive = 1;
      for (int node = child;
           !trie[node].final && trie[node].next.size() == 1;) {
        auto [nextCode, nextNode] = *trie[node].next.begin();
        if (nextCode != code)
          break;
        ++consecutive;
        node = nextNode;
      }
      const int canSkip = population(unpaired) - 2 * consecutive;
      for (Bits leftOptions = unpaired; leftOptions;
           leftOptions &= leftOptions - 1) {
        int l = leastBit(leftOptions);
        if (population(unpaired & (bit(l) - 1)) > canSkip)
          break;
        if (code == lastCode && l <= lastLeft)
          continue;
        Bits rightOptions = unpaired & ~(bit(l + 1) - 1);
        for (; rightOptions; rightOptions &= rightOptions - 1) {
          int r = leastBit(rightOptions);
          Incidences incidences{};
          countTerminal(l, incidences);
          countTerminal(r, incidences);
          if (component(child, code, l, r, terminalVertex(l), size, code,
                        unpaired ^ bit(l) ^ bit(r), incidences, size, -1))
            return true;
        }
      }
    }
    return false;
  }
  // Store all distinct multisets of path and cycle lengths in one prefix tree.
  // Paths of equal length may be oriented and sorted by their lower terminal.
  void recordShape() {
    std::vector<int> codes = parts;
    for (int c : cycles)
      codes.push_back(100 + c);
    auto key = [](int x) { return x < 100 ? x + 2 : x - 100; };
    std::sort(codes.begin(), codes.end(), [&](int a, int b) {
      return std::pair(key(a), a) < std::pair(key(b), b);
    });
    int node = 0;
    for (int v : codes) {
      auto at = trie[node].next.find(v);
      if (at != trie[node].next.end()) {
        node = at->second;
        continue;
      }
      int id = trie.size();
      trie[node].next[v] = id;
      trie.emplace_back();
      node = id;
    }
    trie[node].final = true;
  }
  void pathShapes(int remaining, int slots, int minLen, int fuel) {
    if (!slots) {
      if (!remaining)
        recordShape();
      return;
    }
    for (int size = minLen; size * slots <= remaining && size / 3 <= fuel;
         ++size) {
      parts.push_back(size);
      pathShapes(remaining - size, slots - 1, size, fuel - size / 3);
      parts.pop_back();
    }
  }
  // Each run of t L1 vertices contributes floor(t/3) vertex-disjoint triples.
  // Pure triangles are excluded by criticality, and dyadic cycles are excluded
  // directly.
  void cycleShapes(int remaining, int minLen, int fuel, int remainingPentagons,
                   int remainingCycles) {
    if (remaining <= 3 * fuel + 2 * (portCount / 2))
      pathShapes(remaining, portCount / 2, 0, fuel);
    if (!remainingCycles)
      return;
    for (int size = minLen; size <= remaining && size / 3 <= fuel; ++size) {
      if (!(size & (size - 1)) || (bipartitePairs && size % 4) ||
          (size == 5 && !remainingPentagons))
        continue;
      cycles.push_back(size);
      cycleShapes(remaining - size, size, fuel - size / 3,
                  remainingPentagons - (size == 5), remainingCycles - 1);
      cycles.pop_back();
    }
  }
  bool check(const std::string &line) {
    std::istringstream in(line);
    in >> order >> tripleBound >> pentagonBound >> bipartitePairs >>
        highCount >> edgeCount;
    zeroCount = 8 - (2 * highCount - edgeCount);
    portCount = edgeCount + 3 * zeroCount;
    if (!in || highCount <= 0 || highCount > 15 || edgeCount < 0 ||
        zeroCount < 0 || zeroCount > 1 || order < 1 || order >= 63 ||
        portCount >= 63 || portCount % 2)
      throw std::logic_error("bad case");
    for (int i = 0; i < edgeCount; ++i) {
      int a, b;
      if (!(in >> a >> b) || a < 0 || a >= b || b >= highCount ||
          std::find(edges.begin(), edges.end(), std::make_pair(a, b)) !=
              edges.end())
        throw std::logic_error("invalid projection edge");
      edges.emplace_back(a, b);
      toggleEdge(a, highCount + i);
      toggleEdge(b, highCount + i);
    }
    const int firstInterior = highCount + edgeCount + zeroCount;
    const int interiorCount = order - firstInterior;
    cycleShapes(interiorCount, 5, tripleBound, pentagonBound,
                order - 3 * highCount > 8 ? 4 : 5);
    return completeShape(0, bit(portCount) - 1, firstInterior, -1, -1);
  }
};
int main() {
  std::string s;
  while (std::getline(std::cin, s)) {
    Completion search;
    auto ok = search.check(s);
    std::cout << ok << " " << search.trie.size() << " " << search.calls << " "
              << search.componentCalls << " " << s << std::endl;
    if (ok)
      return 1;
  }
}
