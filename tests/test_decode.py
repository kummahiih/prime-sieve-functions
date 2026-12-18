"""Exact checks for inversion of an unlabeled two-walker agreement law.

Input is a permutation of a complete leading segment, including the hub.
Renormalizing that segment preserves ratios. Missing interior ranks or
rounded probabilities are outside the model.
"""
from fractions import Fraction
from math import gcd, isqrt, prod
import unittest


def exact_root(x):
    y = Fraction(isqrt(x.numerator), isqrt(x.denominator))
    if y*y != x:
        raise ValueError("inexact square root")
    return y


def positive_integer(x):
    if x <= 0 or x.denominator != 1:
        raise ValueError("expected a positive integer")
    return x.numerator


def decode(probabilities):
    """Return certified processed primes and rough labels, if resolved."""
    hub, *rest = sorted(probabilities, reverse=True)
    weights = [exact_root(x / hub) for x in rest]
    remaining = Fraction(1)
    processed = []
    for i, (a, c) in enumerate(zip(weights, weights[1:])):
        test = (remaining - a) / c
        if test <= 0 or test.denominator != 1:
            # Keep the first unprocessed prime itself in the rough tail.
            return processed, [positive_integer(remaining / x) for x in weights[i:]]
        processed.append(positive_integer(remaining / a))
        remaining -= a
    # The last weight has no successor. A finite prefix cannot certify infinity.
    return processed, None


def rebuild(processed, rough, limit):
    """Expand each rough part (including 1) by the processed prime powers."""
    values = [1] + [n for n in rough if n <= limit]
    for p in processed:
        bases = values.copy()
        power = p
        while power <= limit:
            values.extend(x*power for x in bases if x*power <= limit)
            power *= p
    return sorted(values)


def row_squares(processed, limit):
    """Forward calculation by the row rule, without subtracting weights.

    Row x keeps multiples x*j avoiding each smaller processed prime.
    For a coprime row, count allowed j modulo their product by CRT.
    """
    squares = [Fraction(1)]
    period = allowed = 1
    for x in range(2, limit+1):
        if gcd(x, period) == 1:
            squares.append(Fraction(allowed, x*period)**2)
        if x in processed:
            period *= x
            allowed *= x-1
    return squares


def law(squares):
    total = sum(squares)
    return [s / total for s in squares[1::2] + squares[::2]]


LIMIT = 257
PRIMES = [n for n in range(2, LIMIT+1) if all(n % d for d in range(2, isqrt(n)+1))]


class DecodeTests(unittest.TestCase):
    def test_from_period_counts(self):
        for r in range(6):
            stage = PRIMES[:r]
            period = prod(stage)
            squares = [Fraction(1)]
            for x in range(2, 65):
                # Count surviving targets in one full period of multiples.
                hits = sum(all(p >= x or x*j % p for p in stage)
                           for j in range(1, period+1))
                if hits:
                    squares.append(Fraction(hits, x*period)**2)
            self.assertEqual(squares, row_squares(stage, 64))
            self.assertEqual(decode(law(squares))[0], stage)

    def test_finite_stages_and_unique_expansion(self):
        for r in range(len(PRIMES)-1):
            with self.subTest(r=r):
                stage = PRIMES[:r]
                squares = row_squares(stage, LIMIT)
                primes, rough = decode(law(squares))
                self.assertEqual(primes, stage)
                self.assertEqual(rough, [n for n in range(2, LIMIT+1)
                                         if all(n % p for p in stage)])
                self.assertEqual(rebuild(primes, rough, LIMIT), list(range(1, LIMIT+1)))
                # Hub, r processed rows and exactly two more suffice.
                self.assertEqual(decode(law(squares[:r+3])), (stage, rough[:2]))

    def test_indistinguishable_prefixes(self):
        infinite = row_squares(PRIMES, LIMIT)
        for r in range(len(PRIMES)):
            with self.subTest(r=r):
                finite = row_squares(PRIMES[:r], LIMIT)
                prefix = law(infinite[:r+2])
                self.assertEqual(prefix, law(finite[:r+2]))
                self.assertEqual(decode(prefix), (PRIMES[:r], None))

    def test_reject_nonsquare_ratio(self):
        with self.assertRaises(ValueError):
            decode([Fraction(1, 3), Fraction(2, 3)])


if __name__ == "__main__":
    unittest.main()
