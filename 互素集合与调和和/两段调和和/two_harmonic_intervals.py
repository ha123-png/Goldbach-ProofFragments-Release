"""Exhaust positive-integer sums of two harmonic intervals of bounded length."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement


@lru_cache(maxsize=32768)
def block_sum(start, length):
    return sum((Fraction(1, start + i) for i in range(length)), Fraction())


def search(max_length):
    solutions = set()
    for r in range(1, max_length + 1):
        for s in range(1, max_length + 1):
            for a in range(1, r + s + 1):
                first = block_sum(a, r)
                # Choose a <= b. The other block is largest when b = a.
                upper_target = int(first + block_sum(a, s))
                for target in range(int(first) + 1, upper_target + 1):
                    needed = target - first
                    # s / b >= needed; strict decrease gives at most one b.
                    lo, hi = a, int(s / needed)
                    while lo <= hi:
                        b = (lo + hi) // 2
                        value = block_sum(b, s)
                        if value > needed:
                            lo = b + 1
                        elif value < needed:
                            hi = b - 1
                        else:
                            intervals = tuple(sorted(((a, a + r - 1), (b, b + s - 1))))
                            solutions.add((intervals, target))
                            break
    return solutions


if __name__ == "__main__":
    limit = 40
    solutions = search(limit)
    # Independent exhaustive check for length <= 2: a <= 4 and b <= 2*lcm(1,...,5).
    small = [(a, a + r - 1) for a in range(1, 121) for r in (1, 2)]
    naive = set()
    for left, right in combinations_with_replacement(small, 2):
        total = block_sum(left[0], left[1] - left[0] + 1) + block_sum(right[0], right[1] - right[0] + 1)
        if total.denominator == 1:
            naive.add((tuple(sorted((left, right))), int(total)))
    assert search(2) == naive
    print("a\tb\tc\td\tinteger_sum")
    for (((a, b), (c, d)), target) in sorted(solutions):
        print(a, b, c, d, target, sep="\t")
    print("max_length", limit, "unordered", len(solutions), "ordered",
          sum(1 if left == right else 2 for (left, right), _ in solutions), sep="\t")
