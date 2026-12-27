"""Finite rational test from Exact.lean. No floating point arithmetic."""
from fractions import Fraction as Q
from itertools import product


def coords(x, y, z):
    # bit order i, j, k, l from least significant to most significant
    return [0, Q(1, 2), Q(1, 2), 1, x, z, z, 1, x, z, z, 1, y, 1, 1, 1]


def level(X, m, h):
    """Return a witness for Level h X m, or None. None rules out this table."""
    assert m >= 1 and len(h) == 16 and not any(isinstance(t, float) for t in h)
    n = len(X)
    assert all(len(row) == 4 and all(t in range(n) for t in row) for row in X)
    partitions = []
    for s in range(16):
        blocks = {}
        for a, row in enumerate(X):
            key = tuple(row[i] for i in range(4) if s >> i & 1)
            blocks.setdefault(key, []).append(a)
        partitions.append(list(blocks.values()))

    def fits(b, blocks, target):
        intervals = []
        for block in blocks:
            lo = Q(sum(b[a] for a in block), m)
            intervals.append((lo, lo + Q(len(block), m)))
        c = left = right = Q(0)
        for j in range(1, m + 1):
            c += Q(1, j * 2**j)
            for lo, hi in intervals:
                left += lo * max(0, 1 - hi)**j / j
                right += hi * max(0, 1 - lo)**j / j
            error = (len(blocks) + 2 * abs(target)) / j
            if not left - error <= c * target <= right + error:
                return False
        return True

    for b in product(range(m + 1), repeat=n):
        if sum(b) <= m <= sum(b) + n:
            if all(fits(b, blocks, Q(t)) for blocks, t in zip(partitions, h)):
                return b
    return None


if __name__ == "__main__":
    one = [(0, 0, 0, 0)]
    two = one + [(1, 1, 1, 1)]
    for m in (1, 3, 8, 12):
        assert level(one, m, [0] * 16) is not None
        assert level(two, m, [0] + [1] * 15) is not None
    assert level(one, 12, coords(Q(1, 2), 1, Q(3, 4))) is None
    print("Constant and fair-bit witnesses passed. The singleton table failed at level 12.")
