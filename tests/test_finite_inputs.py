"""Cross-check the 1,000-vertex certificate directly from the ordered edge rule."""

from fractions import Fraction
from math import gcd, isqrt
import unittest


N = 1000
LABELS = range(1, N + 1)


def incoming_edges():
    """Enumerate proper divisors by rows, including the hub."""
    rows = [set() for _ in range(N + 1)]
    for x in LABELS:
        for target in range(2 * x, N + 1, x):
            rows[target].add(x)
    return rows


def undirected_degrees(rows):
    neighbors = [row.copy() for row in rows]
    for target in LABELS:
        for x in rows[target]:
            neighbors[x].add(target)
    return [len(row) for row in neighbors]


def stages():
    """Claim each composite at most once and keep its two incoming links."""
    rows = incoming_edges()
    primes = [x for x in range(2, isqrt(N) + 1) if rows[x] == {1}]
    yield undirected_degrees(rows)
    claimed = set()
    for p in primes:
        for target in range(2 * p, N + 1, p):
            if target not in claimed:
                rows[target] = {1, p}
                claimed.add(target)
        yield undirected_degrees(rows)


def divisors(x):
    """Use factor pairs to count divisors independently of the incidence lists."""
    return sum(1 if d * d == x else 2 for d in range(1, isqrt(x) + 1)
               if x % d == 0)


class FiniteInputTests(unittest.TestCase):
    def test_squared_norm_by_divisor_pairs(self):
        degrees = undirected_degrees(incoming_edges())
        h = [N // x for x in LABELS]
        t = [divisors(x) - 2 for x in LABELS]
        self.assertEqual(degrees[1:], [a + b for a, b in zip(h, t)])
        terms = (sum(a * a for a in h), 2 * sum(a * b for a, b in zip(h, t)),
                 sum(b * b for b in t))
        self.assertEqual(terms, (1639093, 30574, 50807))
        self.assertEqual(sum(d * d for d in degrees), sum(terms))
        self.assertEqual(sum(terms), 1720474)

    def test_taylor_separation(self):
        norm = sum(d**2 for d in undirected_degrees(incoming_edges()))
        u = Fraction(262000 * 33**2, 16 * norm)
        self.assertEqual(u, Fraction(285318000, 27527584))
        term = total = Fraction(1)
        for i in range(1, 18):
            term *= u / i
            total += term
        rhs = Fraction(80 * norm, 67**2)
        self.assertTrue(30661 < rhs < 30662 < 31102 < total < 31103)

    def test_leading_degrees_and_competitors(self):
        leading = (
            [(1, 999), (2, 500), (3, 333), (4, 251), (5, 200)],
            [(1, 999), (2, 500), (3, 167), (5, 100), (7, 71)],
            [(1, 999), (2, 500), (3, 167), (5, 67), (7, 47)],
        )
        history = list(stages())
        self.assertEqual(len(history), 12)
        for r, modulus in enumerate((1, 2, 6)):
            degree = history[r]
            ranked = sorted(LABELS, key=degree.__getitem__, reverse=True)
            self.assertEqual([(x, degree[x]) for x in ranked[:5]], leading[r])
            self.assertGreater(degree[ranked[4]], degree[ranked[5]])
            for x in range(2, N + 1):
                if gcd(x, modulus) == 1:
                    cofactors = sum(gcd(j, modulus) == 1
                                    for j in range(1, N // x + 1))
                    self.assertEqual(degree[x], cofactors + divisors(x) - 2)
                elif x in (2, 3):
                    self.assertEqual(degree[x], history[r - 1][x])
                else:
                    self.assertEqual(degree[x], 2)
            others = set(ranked[4:])
            self.assertLessEqual(max(degree[x] for x in others if x < 100),
                                 (216, 87, 63)[r])
            self.assertLessEqual(max(degree[100:]), (70, 65, 63)[r])
        for degree in history[2:]:
            ranked = sorted(LABELS, key=degree.__getitem__, reverse=True)
            self.assertEqual([(x, degree[x]) for x in ranked[:4]], leading[2][:4])
            self.assertLess(degree[ranked[4]], 67)


if __name__ == "__main__":
    unittest.main()
