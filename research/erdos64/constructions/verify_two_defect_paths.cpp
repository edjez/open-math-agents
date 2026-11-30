// Refute graphs of bounded order with at most two degree-two vertices.
// The single-defect bound and critical-graph reduction are recorded alongside
// the census. Reuse the established adjacency, path and rotation primitives.
#define ERDOS64_DEGREE_PATHS_NO_MAIN
#include "verify_marked_paths.cpp"

struct TwoDefectSearch {
  Census<8> graph;
  int firstMark, secondMark;
  Bits earlierPositions;
  bool criticalPrunes;
  std::uint64_t reusedPositions = 0;
  std::uint64_t calls = 0, residualRoots = 0, residualStates = 0;

  TwoDefectSearch(int n, int cap, int second, Bits closedPositions,
                  bool critical)
      : graph(n, cap, false, true, true, false, false, false),
        firstMark(second < 0 ? -1 : 0), secondMark(second),
        earlierPositions(closedPositions), criticalPrunes(critical) {}

  // A spanning path beginning at either actual marked vertex has the original
  // longest length. Its other mark at an already exhausted position gives
  // an instance of an earlier case for this exact ambient and path order.
  bool coveredPosition(const Path &path) const {
    if (!earlierPositions || firstMark < 0 || secondMark >= graph.n)
      return false;
    int other;
    if (path[0] == firstMark)
      other = secondMark;
    else if (path[0] == secondMark)
      other = firstMark;
    else
      return false;
    for (Bits positions = earlierPositions; positions;) {
      int j = pop(positions);
      if (path[j] == other)
        return true;
    }
    return false;
  }
  int missing(int v) const {
    const int minimum = v == firstMark || v == secondMark ? 2 : 3;
    return minimum - __builtin_popcountll(graph.adjacency[v]);
  }
  bool impossible() const {
    if (!criticalPrunes)
      return false;
    if (graph.violates_minimality(-1))
      return true;
    if (firstMark >= 0 && secondMark >= 0 &&
        (graph.adjacency[firstMark] & bit(secondMark)))
      return true;
    Bits neighbors = 0;
    for (int v : {firstMark, secondMark}) {
      if (v < 0)
        continue;
      if (__builtin_popcountll(graph.adjacency[v]) > 2)
        return true;
      neighbors |= graph.adjacency[v];
    }
    while (neighbors)
      if (__builtin_popcountll(graph.adjacency[pop(neighbors)]) > 3)
        return true;
    return false;
  }
  Bits legalEdges(int v, Bits choices, int order) const {
    choices &= ~(graph.adjacency[v] | bit(v));
    graph.path_hits(v, bit(v), std::min(15, order - 1),
                    bit(3) | bit(7) | bit(15), choices);
    return choices;
  }
  Neighborhood extensions(int v) const {
    Neighborhood options{v, {}};
    Bits candidates = legalEdges(v, graph.labels, graph.n);
    while (candidates) {
      const int a = pop(candidates);
      if (missing(v) == 1) {
        options.choices.push_back(bit(a));
      } else {
        Bits others = candidates;
        graph.path_hits(a, bit(a) | bit(v), std::min(14, graph.n - 2),
                        bit(2) | bit(6) | bit(14), others);
        while (others)
          options.choices.push_back(bit(a) | bit(pop(others)));
      }
    }
    return options;
  }
  // Heuristic limits affect which valid path is exhibited at a branch.
  // A missed rotation simply sends more work to ordinary degree completion.
  Neighborhood chooseEndpoint() const {
    Path straight{};
    for (int i = 0; i < graph.n; ++i)
      straight[i] = i;
    std::vector<Path> queue{straight};
    Bits seen = 0;
    Neighborhood best;
    for (std::size_t i = 0; i < queue.size() && i < 100; ++i) {
      Path path = queue[i];
      for (int direction = 0; direction < 2; ++direction) {
        if (coveredPosition(path))
          return Neighborhood{-1, {}, true};
        int v = path[0];
        if (!(seen & bit(v))) {
          seen |= bit(v);
          if (missing(v) > 0) {
            Census<8>::improve(best, extensions(v));
            if (best.choices.empty())
              return best;
          }
        }
        for (int j = 2; j < graph.n && queue.size() < 100; ++j) {
          if (!(graph.adjacency[v] & bit(path[j])))
            continue;
          Path next = path;
          std::reverse(next.begin(), next.begin() + j);
          if (next[0] > next[graph.n - 1])
            std::reverse(next.begin(), next.begin() + graph.n);
          if (std::find(queue.begin(), queue.end(), next) == queue.end())
            queue.push_back(next);
        }
        std::reverse(path.begin(), path.begin() + graph.n);
      }
    }
    return best;
  }
  bool fill(int v, int need, int order, Bits choices) {
    if (!need)
      return complete(order);
    if (order + need <= graph.cap) {
      for (int i = order; i < order + need; ++i)
        graph.toggle(v, i);
      bool ruledOut = complete(order + need);
      for (int i = order; i < order + need; ++i)
        graph.toggle(v, i);
      if (!ruledOut)
        return false;
    }
    choices = legalEdges(v, choices, order);
    while (choices) {
      int w = pop(choices);
      graph.toggle(v, w);
      bool ruledOut = fill(v, need - 1, order, choices);
      graph.toggle(v, w);
      if (!ruledOut)
        return false;
    }
    return true;
  }
  bool complete(int order) {
    ++residualStates;
    if (impossible() || graph.longer_path(order))
      return true;
    int pick = -1, need = 0, best = 1000;
    Bits choices = 0;
    for (int v = 0; v < order; ++v) {
      int deficit = missing(v);
      if (deficit <= 0)
        continue;
      Bits legal = legalEdges(v, bit(order) - 1, order);
      int score = __builtin_popcountll(legal) + graph.cap - order - deficit;
      if (score < best) {
        pick = v;
        need = deficit;
        best = score;
        choices = legal;
      }
    }
    if (pick < 0) {
      std::cerr << "unresolved graph, order " << order << ", marks "
                << firstMark << " " << secondMark << "\n";
      for (int v = 0; v < order; ++v)
        for (int w = v + 1; w < order; ++w)
          if (graph.adjacency[v] & bit(w))
            std::cerr << v << " " << w << "\n";
      return false;
    }
    // Without a marked longest-path endpoint the two actual marks may be
    // discovered during completion, including among previously unseen vertices.
    if (secondMark < 0) {
      int &slot = firstMark < 0 ? firstMark : secondMark;
      slot = pick;
      bool ruledOut = fill(pick, need - 1, order, choices);
      slot = -1;
      if (!ruledOut)
        return false;
    }
    return fill(pick, need, order, choices);
  }
  bool visit() {
    if (impossible())
      return true;
    ++calls;
    if (graph.closed.count(graph.key))
      return true;
    auto step = chooseEndpoint();
    if (step.reused) {
      ++reusedPositions;
      graph.remember_closed();
      return true;
    }
    if (step.vertex < 0) {
      ++residualRoots;
      if (!complete(graph.n + (secondMark == graph.n)))
        return false;
    } else {
      for (Bits group : step.choices) {
        graph.toggle_group(step.vertex, group);
        bool ruledOut = visit();
        graph.toggle_group(step.vertex, group);
        if (!ruledOut)
          return false;
      }
    }
    graph.remember_closed();
    return true;
  }
};

int main(int argc, char **argv) {
  int cap = 0, only = 0;
  bool critical = true, rebase = true;
  bool valid = argc >= 2 && read_order(argv[1], cap) && cap >= 3 && cap <= 32;
  for (int i = 2; i < argc && valid; ++i) {
    std::string_view option = argv[i];
    if (option == "--no-rebase")
      rebase = false;
    else if (option == "--unrestricted")
      critical = false;
    else if (only || !read_order(option, only) || only > cap)
      valid = false;
  }
  if (!valid) {
    std::cerr << "usage: verify_two_defect_paths AMBIENT [PATH_ORDER] "
                 "[--no-rebase] [--unrestricted] (3 <= AMBIENT <= 32)\n";
    return 2;
  }
  for (int n = 1; n <= cap; ++n) {
    if (only && n != only)
      continue;
    std::uint64_t calls = 0, roots = 0, states = 0, reused = 0;
    Bits closedPositions = 0;
    // A graph of minimum degree two admits a simple path of order three.
    if (n >= 3)
      for (int j = -1; j <= n; ++j) {
        // j=-1 covers no marked endpoint on any longest path. Otherwise
        // the first vertex is marked. j=n designates a second mark outside.
        if (j == 0 || (critical && j == 1) || (j == n && cap == n))
          continue;
        TwoDefectSearch search(n, cap, j, rebase ? closedPositions : 0,
                               critical);
        if (!search.visit())
          return 1;
        if (j >= 1 && j < n)
          closedPositions |= bit(j);
        reused += search.reusedPositions;
        calls += search.calls;
        roots += search.residualRoots;
        states += search.residualStates;
      }
    std::cout << "order " << n << " cap " << cap << " calls " << calls
              << " residual " << roots << " states " << states << " reused "
              << reused << std::endl;
  }
}
