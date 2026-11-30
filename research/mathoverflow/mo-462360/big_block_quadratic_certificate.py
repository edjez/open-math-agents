"""Integer certificate for H1 of Left to Solve reduction mo-462360.R1."""

from itertools import accumulate
from math import comb


def bell_enclosures(limit):
    # Bell's triangle starts with [1]. Its next row is the cumulative sum
    # of [previous last entry] + previous row. Its first entry is Bell(n).
    lower = upper = [1]
    scale = 0
    output = []
    for n in range(limit + 1):
        output.append((lower[0], upper[0], scale))
        if n == limit:
            break
        lower = list(accumulate([lower[-1], *lower]))
        upper = list(accumulate([upper[-1], *upper]))
        shift = max(0, upper[-1].bit_length() - 90)
        if shift:
            bias = (1 << shift) - 1
            lower = [x >> shift for x in lower]
            upper = [(x + bias) >> shift for x in upper]
            scale += shift
    return output


def separated(bells, left, step):
    # Prove 2 b(left) b(left+2*step) <= b(left+step)^2 for b(n)=Bell(n)/n!.
    _, lo_upper, lo_scale = bells[left]
    mid_lower, _, mid_scale = bells[left + step]
    _, hi_upper, hi_scale = bells[left + 2 * step]
    lhs = 2 * lo_upper * hi_upper * comb(left + step, step)
    rhs = mid_lower**2 * comb(left + 2 * step, step)
    delta = lo_scale + hi_scale - 2 * mid_scale
    return lhs << max(0, delta) <= rhs << max(0, -delta)


def exact_small(n, j):
    bells = [1]
    for i in range(n):
        bells.append(sum(comb(i, k) * bells[k] for k in range(i + 1)))

    def one(m):
        return sum(comb(m, r) * bells[m - r] for r in range(j, m + 1))

    two = sum(comb(n, r) * one(n - r) for r in range(j, n + 1))
    return one(n) ** 2 - 2 * bells[n] * two


def check():
    # Each row in H1 has k=n-2j between 1 and 5806 and j >= k+1.
    # Monotonicity in the two endpoints lets any symmetric subinterval of
    # [k,k+2j] certify the entire interval. Use [U,3L+2] for L <= k <= U,
    # dropping the final endpoint by one when the length is odd.
    blocks = []
    first = 3
    while first <= 5806:
        last = min(5806, first + first // 6)
        blocks.append((first, last, (3 * first + 2 - last) // 2))
        first = last + 1
    bells = bell_enclosures(max(end + 2 * step for _, end, step in blocks))
    for first, last, step in blocks:
        assert separated(bells, last, step), (first, last)
    assert separated(bells, 1, 3) and separated(bells, 2, 4)
    exact = [exact_small(5, 2), exact_small(8, 3)]
    assert min(exact) >= 0
    return len(blocks), exact


if __name__ == '__main__':
    count, exceptions = check()
    print(f'{count} interval certificates passed. Small discriminants: {exceptions}.')
