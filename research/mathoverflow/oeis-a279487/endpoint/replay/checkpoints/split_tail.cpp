#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

namespace {

constexpr int low = 44;
constexpr int high = 89;
constexpr int goal = 64674419;
constexpr int degree = 34885686;

int fourth(int i) { return i * i * i * i; }

struct Node {
    int i;
    int n;
    int left = -1;
    int right = -1;
    int leaves = 1;
    std::int64_t value = 0;
};

std::vector<int> coefficients() {
    std::vector<int> c(degree / 2 + 1);
    c[0] = 1;
    int last = 0;
    for (int i = 1; i <= low; ++i) {
        const int weight = fourth(i);
        last = std::min(last + weight, degree / 2);
        for (int j = last; j >= weight; --j) c[j] -= c[j - weight];
    }
    return c;
}

int build(std::vector<Node>& nodes, const std::vector<int>& c, int i, int n) {
    Node node{i, n};
    if (i > high || n < fourth(i)) {
        if (n <= degree) node.value = c[std::min(n, degree - n)];
    } else {
        node.left = build(nodes, c, i + 1, n);
        node.right = build(nodes, c, i + 1, n - fourth(i));
        node.leaves = nodes[node.left].leaves + nodes[node.right].leaves;
        node.value = nodes[node.left].value - nodes[node.right].value;
    }
    nodes.push_back(node);
    return static_cast<int>(nodes.size()) - 1;
}

void emit(const std::vector<Node>& nodes, int id, int max_leaves) {
    const auto& node = nodes[id];
    const bool split = node.leaves > max_leaves;
    if (split) {
        emit(nodes, node.left, max_leaves);
        emit(nodes, node.right, max_leaves);
    }
    std::cout << "  have shard" << id << " : tailSum lowAt " << high + 1 - node.i << ' '
              << node.i << ' ' << node.n << " = " << node.value << " := by\n";
    if (split) {
        std::cout << "    exact tail_branch (t := " << high - node.i << ") (i := " << node.i
                  << ") (n := " << node.n << ") (by decide) shard" << node.left << " shard" << node.right << '\n';
    } else {
        std::cout << "    decide +kernel\n";
    }
    std::cout << '\n';
}

}  // namespace

int main(int argc, char** argv) {
    const int max_leaves = argc == 2 ? std::atoi(argv[1]) : 2048;
    if (max_leaves < 1) return 2;
    std::vector<Node> nodes;
    const int root = build(nodes, coefficients(), low + 1, goal);
    assert(nodes[root].leaves == 227415 && nodes[root].value == 0);
    std::cout << R"(import SplitPilot

namespace CompactEndpoint
open PackedSubset

theorem tail_branch {get : ℕ → ℤ} {t i n : ℕ} {l r : ℤ}
    (h : ¬ n < i^4) (hl : tailSum get t (i+1) n = l)
    (hr : tailSum get t (i+1) (n-i^4) = r) : tailSum get (t+1) i n = l-r := by
  rw [tailSum, if_neg h, hl, hr]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem endpoint_tail : tailSum lowAt 45 45 64674419 = 0 := by
)";
    emit(nodes, root, max_leaves);
    std::cout << "  exact shard" << root << "\n\nend CompactEndpoint\n";
}
