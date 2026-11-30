#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;

// Tags 0 and 1 are the singleton and triangle. Tags 2--4 orient H7,
// tags 5--7 orient H15, and tag 8 is the symmetric seven-vertex pole.
int next_power(int m) {
  int q = 4;
  while (q < m)
    q *= 2;
  return q;
}
int gadget_order(int z) {
  if (z == 8)
    return 7;
  return z < 2 ? 1 + 2 * z : z < 5 ? 7 : 15;
}
int turn_minimum(int z, int off) {
  if (z == 8)
    return 3;
  if (z < 2)
    return 1 + z;
  if (z < 5)
    return 3 + (z - 2 == off);
  return 4 + 2 * (z - 5 == off);
}
int main(int argc, char **argv) {
  if (argc != 2) {
    cerr << "Supply the graph6 census file." << endl;
    return 1;
  }
  ifstream input(argv[1]);
  if (!input)
    return 1;
  string s;
  map<int, int> base_counts;
  map<int, long> order_counts;
  map<array<uint64_t, 3>, long> signatures;
  while (input >> s) {
    vector<vector<int>> b(s[0] - 63);
    int n = b.size(), bit = 0;
    assert(n >= 4 && n <= 14);
    base_counts[n]++;
    assert(s.size() == 1 + (n * (n - 1) / 2 + 5) / 6);
    for (int j = 1; j < n; j++)
      for (int i = 0; i < j; i++, bit++)
        if (((s[1 + bit / 6] - 63) >> (5 - bit % 6)) & 1) {
          b[i].push_back(j);
          b[j].push_back(i);
        }
    for (const auto &neighbors : b)
      assert(neighbors.size() == 3);
    for (int root = 0; root < n; root++) {
      vector<int> vertices(n);
      for (int j = 0; j < n; j++)
        vertices[j] = j;
      vertices.erase(vertices.begin() + root);
      vector<vector<pair<int, int>>> cycles, paths;
      vector<int> port_pairs;
      // Store the index of the unused neighbor at each vertex visited.
      auto turns = [&](vector<int> p, bool closed) {
        int l = p.size();
        vector<pair<int, int>> v;
        for (int i = 0; i < l; i++) {
          int u = p[i],
              x = i        ? p[i - 1]
                  : closed ? p[l - 1]
                           : root,
              y = i + 1 < l ? p[i + 1]
                  : closed  ? p[0]
                            : root;
          int o = 0;
          while (b[u][o] == x || b[u][o] == y)
            o++;
          v.push_back({u, o});
        }
        return v;
      };
      for (int r : vertices) {
        vector<int> p{r};
        int mask = 1 << r;
        auto dfs = [&](auto &self) -> void {
          int x = p.back();
          if (p.size() > 1 &&
              binary_search(b[root].begin(), b[root].end(), r) &&
              binary_search(b[root].begin(), b[root].end(), x) && r < x) {
            paths.push_back(turns(p, false));
            port_pairs.push_back(r * n + x);
          }
          for (int y : b[x]) {
            if (y == r && p.size() >= 3 && p[1] < x &&
                *min_element(p.begin(), p.end()) == r)
              cycles.push_back(turns(p, true));
            if (y == root || (mask >> y & 1))
              continue;
            p.push_back(y);
            mask ^= 1 << y;
            self(self);
            mask ^= 1 << y;
            p.pop_back();
          }
        };
        dfs(dfs);
      }
      vector<int> order = vertices, cycle_counts(n);
      for (auto &c : cycles)
        for (auto [v, o] : c)
          cycle_counts[v]++;
      sort(order.begin(), order.end(),
           [&](int i, int j) { return cycle_counts[i] > cycle_counts[j]; });
      vector<int> t(n, -1);

      // For a fixed known lower endpoint and number of unknown visits, find
      // the largest known upper endpoint for which ANY completion could still
      // fit strictly between consecutive dyadic lengths. Every unknown is
      // given the most favorable possible turn for its chosen order.
      static int threshold[25][151];
      static bool built = false;
      if (!built) {
        built = true;
        for (int m = 0; m < 25; m++)
          for (int a = 0; a <= 150; a++) {
            int maxu = -10000;
            for (int h = 0; h <= m; h++)
              for (int f = 0; f + h <= m; f++)
                for (int g = 0; g + h + f <= m; g++) {
                  int r = m - h - f - g;
                  maxu = max(maxu, next_power(a + 6 * h + 4 * f + 2 * g + r) -
                                       1 - (15 * h + 7 * f + 3 * g + r));
                }
            threshold[m][a] = maxu;
          }
      }
      sort(cycles.begin(), cycles.end(),
           [](auto &a, auto &b) { return a.size() < b.size(); });
      vector<vector<pair<int, int>>> cycle_visits(n);
      vector<int> lower(cycles.size()), upper(cycles.size()),
          unassigned(cycles.size());
      for (int k = 0; k < cycles.size(); k++) {
        unassigned[k] = cycles[k].size();
        for (auto [v, o] : cycles[k])
          cycle_visits[v].push_back({k, o});
      }
      // Update every affected cycle and prune an impossible partial assignment.
      auto change = [&](int v, int z, int sign) {
        bool ok = true;
        for (auto [k, o] : cycle_visits[v]) {
          lower[k] += sign * turn_minimum(z, o);
          upper[k] += sign * gadget_order(z);
          unassigned[k] -= sign;
          if (upper[k] > threshold[unassigned[k]][lower[k]])
            ok = false;
        }
        return ok;
      };
      auto assign_gadgets = [&](auto &self, int d, int size) -> void {
        if (d == order.size()) {
          if (size > 15) {
            cerr << "Unclassified pole of order " << size << endl;
            exit(2);
          }
          order_counts[size]++;
          map<int, uint64_t> masks;
          for (int i = 0; i < paths.size(); i++) {
            int a = 0, b = 0;
            for (auto [v, o] : paths[i]) {
              a += turn_minimum(t[v], o);
              b += gadget_order(t[v]);
            }
            assert(b < 63);
            masks[port_pairs[i]] |= ((1ULL << (b + 1)) - (1ULL << a));
          }
          assert(masks.size() == 3);
          if (masks.size() == 3) {
            array<uint64_t, 3> mask;
            int z = 0;
            for (auto [k, x] : masks)
              mask[z++] = x;
            sort(mask.begin(), mask.end());
            for (uint64_t path_lengths : mask) {
              // Every claimed row attains its order as a transit for every pair.
              if ((path_lengths >> size) != 1) {
                cerr << "Transit signature and order disagree." << endl;
                exit(2);
              }
            }
            signatures[mask]++;
          }
          return;
        }
        for (int z = 0; z < 9; z++) {
          t[order[d]] = z;
          if (change(order[d], z, 1))
            self(self, d + 1, size + gadget_order(z));
          change(order[d], z, -1);
        }
        t[order[d]] = -1;
      };
      assign_gadgets(assign_gadgets, 0, 0);
    }
  }
  for (auto [n, count] : base_counts)
    cout << "base order " << n << " graphs " << count << endl;
  for (auto [m, count] : signatures)
    cout << "transit masks " << m[0] << " " << m[1] << " " << m[2]
         << ", assignments " << count << endl;
  const map<int, int> expected_counts{{4, 1},   {6, 2},   {8, 5},
                                      {10, 19}, {12, 85}, {14, 509}};
  const map<array<uint64_t, 3>, long> expected_signatures{
      {{12, 12, 12}, 4},
      {{240, 248, 248}, 26},
      {{248, 248, 248}, 14},
      {{65472, 65520, 65520}, 53}};
  return (base_counts == expected_counts && signatures == expected_signatures)
             ? 0
             : 3;
}
