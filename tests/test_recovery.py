"""Independent exact checks for ranked agreement ratios and sample bounds."""

from fractions import Fraction
from itertools import combinations
from math import factorial, isqrt
import unittest


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


PRIMES = tuple(p for p in range(2, 50) if prime(p))


def raw_ratios(r, k, length):
    """Count surviving cofactor densities row by row, omitting the hub."""
    ratios = []
    x = 2
    while len(ratios) < length:
        weight = Fraction(1, x)
        for p in PRIMES[:r]:
            if p >= x:
                break
            if x % p == 0:
                weight = 0
                break
            weight *= Fraction(p - 1, p)
        if weight:
            ratios.append(weight ** k)
        x += 1
    return ratios


def fits(word, received, radius, errors, erased):
    """Compare raw probability ratios with their own relative error bands."""
    missing = sum(v is None for v in received)
    wrong = sum(v is not None and abs(v - x) > radius * x
                for x, v in zip(word, received, strict=True))
    return missing <= erased and wrong <= errors


def degree_history(n):
    """Build every incoming edge first. Delete redundant edges by target."""
    degree = [n - 1] + [1] * (n - 1)
    remove = {p: [] for p in range(2, isqrt(n) + 1) if prime(p)}
    for child in range(2, n + 1):
        parents = [x for x in range(2, child) if child % x == 0]
        for x in parents:
            degree[x - 1] += 1
            degree[child - 1] += 1
        if parents:
            remove[parents[0]].extend((x, child) for x in parents[1:])
    yield tuple(degree)
    for targets in remove.values():
        for x, child in targets:
            degree[x - 1] -= 1
            degree[child - 1] -= 1
        yield tuple(degree)


class RecoveryTests(unittest.TestCase):
    def test_exact_prefix_hamming_distance(self):
        for k in (2, 3):
            words = [raw_ratios(r, k, 16) for r in range(8)]
            for r, t in combinations(range(len(words)), 2):
                x, y = words[r], words[t]
                self.assertEqual(x, sorted(x, reverse=True))
                for length in range(17):
                    self.assertEqual(sum(a != b for a, b in zip(x[:length], y[:length])),
                                     max(0, length - r - 1))

    def test_sharp_relative_band_with_substitutions_and_erasures(self):
        for k in (2, 3):
            for r, t in combinations(range(8), 2):
                p = PRIMES[r]
                c = Fraction(p - 1, p) ** k
                radius = (1 - c) / (1 + c)
                for errors in range(3):
                    for erased in range(3):
                        length = r + 2 + 2 * errors + erased
                        x, y = (raw_ratios(j, k, length) for j in (r, t))
                        b = r + 1  # First differing slot, indexed from zero.
                        self.assertEqual(y[b], c * x[b])
                        self.assertTrue(all(v <= c * u for u, v in zip(x[b:], y[b:])))
                        below = radius * Fraction(999, 1000)
                        separate = sum((1 - below) * u > (1 + below) * v
                                       for u, v in zip(x, y))
                        self.assertEqual(separate, 2 * errors + erased + 1)
                        # At equality the two closed bands first touch at slot b.
                        touch = (1 - radius) * x[b]
                        self.assertEqual(touch, (1 + radius) * y[b])
                        received = (x[:b] + [touch]
                                    + [(1 - radius) * u for u in x[b+1:b+1+errors]]
                                    + [None] * erased
                                    + [(1 + radius) * v for v in y[length-errors:]])
                        self.assertEqual(len(received), length)
                        visible = [v for v in received if v is not None]
                        self.assertEqual(visible, sorted(visible, reverse=True))
                        for word in (x, y):
                            self.assertTrue(fits(word, received, radius, errors, erased))
                            self.assertFalse(fits(word, received, below, errors, erased))
                        # One fewer slot always admits a collision, even at zero radius.
                        shorter = x[:b+errors] + [None] * erased + y[b+errors+erased:-1]
                        for word in (x, y):
                            self.assertTrue(fits(word[:-1], shorter, 0, errors, erased))

    def test_finite_templates_and_sample_certificate(self):
        stages = list(degree_history(1000))
        self.assertEqual(len(stages), 12)
        for old, new in zip(stages, stages[1:]):
            self.assertTrue(all(a >= b for a, b in zip(old, new)))
        self.assertTrue(all(d[0] == max(d) == 999 for d in stages))
        templates = [Fraction(sorted(d, reverse=True)[3], 999) for d in stages]
        self.assertEqual(templates[:2], [Fraction(251, 999), Fraction(100, 999)])
        self.assertEqual(set(templates[2:]), {Fraction(67, 999)})
        total = sum(v*v for v in stages[0])
        self.assertEqual(total, 1720474)
        alpha = Fraction(999**2, total)
        B = alpha * min(templates)**2
        gap = min(templates[i] - templates[i + 1] for i in range(2))
        self.assertEqual(gap, Fraction(33, 999))
        self.assertEqual(B, Fraction(67**2, total))
        # A partial sum is a strict lower bound on exp(t) for positive t.
        # This certifies (4/B) exp(-t) < 1/20 without floating-point logs.
        t = 262000 * alpha * gap**2 / 16
        self.assertGreater(t, 0)
        lower = sum(t**j / factorial(j) for j in range(18))
        self.assertLess(4 / (B * lower), Fraction(1, 20))

    def test_finite_rank_tie_despite_different_graphs(self):
        stages = list(degree_history(35))
        self.assertEqual(len(set(stages)), 4)
        ranked = [sorted(d, reverse=True) for d in stages]
        self.assertEqual([d[4] for d in ranked], [7, 3, 3, 2])
        self.assertEqual([d[3] for d in ranked[1:3]], [4, 3])


if __name__ == "__main__":
    unittest.main()
