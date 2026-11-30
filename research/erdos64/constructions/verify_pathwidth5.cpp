#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using VertexMask = uint64_t;
int cardinality(VertexMask x) { return __builtin_popcountll(x); }
int first_vertex(VertexMask x) { return __builtin_ctzll(x); }
template <class F> void for_each_vertex(VertexMask b, F f) {
  while (b) {
    int i = first_vertex(b);
    f(i);
    b &= b - 1;
  }
}
void append_bitmask(string &code, VertexMask mask, int bit_count) {
  for (int offset = 0; offset < bit_count; offset += 8)
    code.push_back(static_cast<char>((mask >> offset) & 255));
}
struct Prefix {
  array<VertexMask, 50> neighbors{};
  VertexMask frontier = 0;
};
constexpr int width = 5;
constexpr int max_cycle_length = 16;
int prefix_order;
bool has_forbidden_path(const Prefix &g, int x, int y, int d, VertexMask used) {
  if (x == y)
    return d == 2 || d == 6 || d == 14;
  if (d >= max_cycle_length - 2)
    return false;
  VertexMask candidates = g.neighbors[x] & ~used;
  while (candidates) {
    int i = first_vertex(candidates);
    candidates &= candidates - 1;
    if (has_forbidden_path(g, i, y, d + 1, used | (1ULL << i)))
      return true;
  }
  return false;
}
// Return the full adjacency matrix (lower triangle) together with the frontier.
// Individualization and color refinement only accelerate the choice of
// labeling.
string canonical_form(const Prefix &g) {
  const int m = prefix_order + 1;
  using Colors = array<unsigned char, 50>;
  auto encode = [&](auto &self, Colors c) -> string {
    array<int, 50> order;
    array<array<unsigned char, 52>, 50> keys;
    while (true) {
      for (int i = 0; i < m; i++) {
        order[i] = i;
        keys[i].fill(0);
        keys[i][0] = c[i];
        for_each_vertex(g.neighbors[i], [&](int j) { keys[i][1 + c[j]]++; });
      }
      sort(order.begin(), order.begin() + m,
           [&](int x, int y) { return keys[x] < keys[y]; });
      int col = 0;
      Colors d{};
      for (int j = 0; j < m; j++) {
        if (j && keys[order[j]] != keys[order[j - 1]])
          col++;
        d[order[j]] = col;
      }
      // Each vertex now has its own color, so the permutation is specified.
      if (col == m - 1) {
        string code;
        code.reserve((m + 1) * m / 8 + 16);
        VertexMask frontier = 0;
        for (int i = 0; i < m; i++)
          if (g.frontier >> order[i] & 1)
            frontier |= 1ULL << i;
        append_bitmask(code, frontier, m);
        for (int j = 0; j < m; j++) {
          VertexMask row = 0;
          for_each_vertex(g.neighbors[order[j]], [&](int v) {
            if (d[v] < j)
              row |= 1ULL << d[v];
          });
          append_bitmask(code, row, j);
        }
        return code;
      }
      // A tied color class remains. Try every representative as a distinguished
      // vertex.
      if (c == d) {
        array<int, 51> count{};
        for (int j = 0; j < m; j++)
          count[c[j]]++;
        int pick = -1;
        for (int j = 0; j <= col; j++)
          if (count[j] > 1 && (pick < 0 || count[j] < count[pick]))
            pick = j;
        string best;
        bool first = true;
        for (int j = 0; j < m; j++)
          if (c[j] == pick) {
            Colors e = c;
            e[j] = col + 1;
            auto t = self(self, e);
            if (first || t < best) {
              first = false;
              best = std::move(t);
            }
          }
        return best;
      }
      c = d;
    }
  };
  Colors c{};
  for (int i = 0; i < m; i++)
    c[i] = g.frontier >> i & 1;
  return encode(encode, c);
}
int main() {
  constexpr int target = 36;
  const vector<size_t> expected{
      1,     1,    2,    4,    10,   27,   41,   80,    200,   521,
      1070,  1668, 2140, 2634, 3524, 5314, 8527, 12980, 16716, 17222,
      14225, 9759, 5951, 3724, 3038, 3047, 2797, 2082,  1245,  582,
      208,   86,   67,   47,   20,   4,    0};

  vector<Prefix> layer(1);
  for (prefix_order = 0; prefix_order <= target; prefix_order++) {
    cout << prefix_order << " " << layer.size() << endl;
    if (layer.size() != expected.at(prefix_order))
      return 2;
    if (layer.empty())
      return 0;
    if (prefix_order == target)
      return 3;
    vector<Prefix> next;
    unordered_set<string> seen;
    // A previously forgotten vertex has no edge to a new vertex.
    for (auto &g : layer) {
      array<int, 6> front;
      int size = 0;
      for_each_vertex(g.frontier, [&](int i) { front[size++] = i; });
      array<unsigned, 64> reject{};
      for (int i = 0; i < size; i++)
        for (int j = 0; j < i; j++)
          if (has_forbidden_path(g, front[i], front[j], 0, 1ULL << front[i])) {
            int pair_mask = (1 << i) | (1 << j);
            for (int neighbor_mask = 0; neighbor_mask < (1 << size);
                 neighbor_mask++)
              if ((neighbor_mask & pair_mask) == pair_mask)
                reject[neighbor_mask] = 1;
          }
      for (int neighbor_mask = 0; neighbor_mask < (1 << size); neighbor_mask++)
        if (!reject[neighbor_mask]) {
          Prefix h = g;
          for_each_vertex(neighbor_mask, [&](int j) {
            int v = front[j];
            h.neighbors[v] |= 1ULL << prefix_order;
            h.neighbors[prefix_order] |= 1ULL << v;
          });
          // Each vertex with degree below three must keep a future neighbor.
          VertexMask available = g.frontier | (1ULL << prefix_order),
                     required = 0;
          for_each_vertex(available, [&](int v) {
            if (cardinality(h.neighbors[v]) < 3)
              required |= 1ULL << v;
          });
          if (cardinality(required) > width)
            continue;
          VertexMask optional = available & ~required;
          for (VertexMask extra = optional;; extra = (extra - 1) & optional) {
            h.frontier = required | extra;
            if (cardinality(h.frontier) <= width) {
              if (!h.frontier) {
                cerr << "completed at " << prefix_order + 1 << endl;
                return 1;
              }
              if (seen.insert(canonical_form(h)).second)
                next.push_back(h);
            }
            if (!extra)
              break;
          }
        }
    }
    layer.swap(next);
  }
}
