"""Small independent checks. Run from the repository root with unittest."""
from collections import Counter
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from math import comb, isqrt
from pathlib import Path
import unittest

# Isolated Python (-I) excludes the working directory from the import path.
script = Path(__file__).resolve().parents[1] / "verify_sieve_family.py"
spec = spec_from_file_location("verify_sieve_family", script)
sieve = module_from_spec(spec)
spec.loader.exec_module(sieve)


def by_target(n, t):
    """Scan all proper divisors of each label, independently of row marking."""
    edges = set()
    for j in range(2, n+1):
        edges.add((1, j))
        parents = [i for i in range(2, j) if j % i == 0]
        if parents and parents[0] <= t:
            parents = parents[:1]
        edges.update((i, j) for i in parents)
    return edges


def degrees(n, edges):
    counts = Counter(v for edge in edges for v in edge)
    return [counts[i] for i in range(n+1)]


def variants(n):
    """Five ways of wiring a graph with the same universal hub."""
    for t in (0, 2, n):
        yield by_target(n, t)
    if n >= 9:  # Both 2 and 3 are active.
        yield (by_target(n, n) - {(2, 6)}) | {(3, 6)}
    hub = {(1, j) for j in range(2, n+1)}
    yield hub | {(x, j) for x in range(2, isqrt(n)+1)
                 for j in range(x*x, n+1, x*x)}


class Term:
    """Evaluate the two boundary sets and directed edges in Theorem 4.

    None represents the identity port. Counts include binary products only.
    """
    def __init__(self, sinks, sources, edges, cost):
        self.sinks, self.sources = sinks, sources
        self.edges, self.cost = edges, cost

    def __add__(self, other):
        return Term(self.sinks | other.sinks, self.sources | other.sources,
                    self.edges | other.edges, self.cost + other.cost)

    def __mul__(self, other):
        sinks = self.sinks - {None}
        sources = other.sources - {None}
        if None in self.sinks:
            sinks.update(other.sinks)
        if None in other.sources:
            sources.update(self.sources)
        cross = set(product(self.sources - {None}, other.sinks - {None}))
        return Term(sinks, sources, self.edges | other.edges | cross,
                    self.cost + other.cost + 1)


def group(labels):
    return Term(set(labels), set(labels), set(), 0)


class FamilyTests(unittest.TestCase):
    def test_distinct_parents_same_labelled_degrees(self):
        for n in range(18, 121):
            baseline = by_target(n, n)

            def reassign(targets):
                modified = set(baseline)
                for target in targets:
                    self.assertLessEqual(9, target)
                    self.assertEqual(target % 6, 0)
                    modified.remove((2, target))
                    modified.add((3, target))
                return modified

            first, second = reassign([12]), reassign([18])
            self.assertNotEqual(first, second)
            self.assertEqual(degrees(n, first), degrees(n, second))
            a = reassign(range(12, n+1, 12))
            b = reassign(range(18, n+1, 12))
            self.assertNotEqual(a, b)
            self.assertLessEqual(max(abs(i-j) for i, j in zip(degrees(n, a), degrees(n, b))), 1)


    def test_candidate_sign_margins(self):
        # Verify the witness rows against rational arithmetic at both
        # ends of the interval for q. The replay scans all 168 active rows.
        for m, z in ((435914, 1250291846552), (435915, 1250292256876)):
            d = {1: 999999, 2: m, 3: 666667-m, 5: 66667}
            primes = (2, 3, 5)
            positive = m == 435915
            hub, two, rest, margin = sieve.candidate_signs(d, z, primes, positive)
            for q in (sieve.LO, sieve.HI):
                r = {x: (x*d[x])**2 - Fraction(q*z, sieve.Q) for x in d}
                self.assertGreater(r[1], 0)
                self.assertEqual(r[2] > 0, positive)
                self.assertTrue(r[5] < r[3] < 0)
                self.assertLess(abs(r[2]), abs(r[3]))
                for interval, exact in ((hub, r[1]), (two, r[2]), (rest, r[3]),
                                        (margin, min(abs(r[p]) for p in primes))):
                    lo, hi = interval
                    self.assertTrue(lo <= exact <= hi)
                    self.assertEqual(hi-lo, 1)
            with self.assertRaises(ArithmeticError):
                sieve.candidate_signs(d, z, primes, not positive)
            d[5] = 200000
            with self.assertRaises(ArithmeticError):
                sieve.candidate_signs(d, z, primes, positive)

    def test_mean_number_of_common_divisors(self):
        for n in range(1, 13):
            labels = range(1, n+1)
            for k in (2, 3):
                counts = sum(all(u % x == 0 for u in sample)
                             for sample in product(labels, repeat=k)
                             for x in labels)
                self.assertEqual(Fraction(counts, n**k),
                                 sum(Fraction(n // x, n)**k for x in labels))

    def test_stages_against_divisor_lists(self):
        for n in range(2, 65):
            full, thin, least, primes = sieve.graph(n)
            expected = by_target(n, 0)
            self.assertEqual(list(full), degrees(n, expected))
            self.assertEqual(primes, [i for i in range(2, n+1)
                                      if all(i % j for j in range(2, i))])
            for i in range(2, n+1):
                self.assertEqual(least[i], next(j for j in range(2, i+1) if i % j == 0))
            for t in (0, *[p for p in primes if p*p <= n], n):
                edges = set(sieve.stage_edges(n, t, primes))
                self.assertEqual(edges, by_target(n, t))
                self.assertLessEqual(edges, expected)
                expected = edges
            self.assertEqual(list(thin), degrees(n, expected))

    def test_conditioning_by_enumerating_independent_steps(self):
        # At equilibrium each directed edge is equally likely. Count all
        # ordered pairs and triples whose destination is the same label.
        for n in (2, 6, 12, 15):
            for edges in variants(n):
                directed = edges | {(j, i) for i, j in edges}
                d = degrees(n, edges)
                sieve.check_walker(n, edges, d)
                for k in (2, 3):
                    count = Counter(step[0][1] for step in product(directed, repeat=k)
                                    if all(v == step[0][1] for _, v in step))
                    agreement = sum(count.values())
                    self.assertEqual(Fraction(agreement, len(directed)**k),
                                     sum(Fraction(x, sum(d))**k for x in d))
                    normalizer = sum(Fraction(x, n)**k for x in d)
                    self.assertEqual(Fraction(agreement, count[1]),
                                     sum(Fraction(x, n-1)**k for x in d))
                    neighbors = [{y for u, y in directed if u == i}
                                 for i in range(1, n+1)]
                    common = sum(len(set.intersection(*sample))
                                 for sample in product(neighbors, repeat=k))
                    self.assertEqual(common, agreement)
                    self.assertEqual(Fraction(common, n**k), normalizer)
                    for i in range(1, n+1):
                        self.assertEqual(Fraction(count[i], agreement),
                                         Fraction(d[i], n)**k / normalizer)

    def test_pruned_reciprocal_by_least_divisor_tuples(self):
        for n in range(2, 13):
            labels = range(2, n+1)
            parent = {j: next(i for i in labels if j % i == 0) for j in labels}
            d = degrees(n, by_target(n, n))
            for k in (2, 3):
                same = sum(all(parent[u] == parent[sample[0]] for u in sample)
                           for sample in product(labels, repeat=k))
                composites = sum(parent[j] != j for j in labels)
                self.assertEqual(sum(Fraction(x, n-1)**k for x in d),
                                 1 + Fraction(same + composites*2**k, (n-1)**k))
                if (n, k) == (12, 2):
                    self.assertEqual((same, composites*2**k), (43, 24))

    def test_fully_pruned_moment(self):
        for n in range(2, 101):
            d = degrees(n, by_target(n, n))
            hits = Counter(next(p for p in range(2, j+1) if j % p == 0)
                           for j in range(2, n+1))
            for k in (1, 2, 3, 6):
                total = (n-1)**k + sum(v**k for v in hits.values())
                self.assertEqual(sum(x**k for x in d),
                                 total + (n-1-len(hits))*2**k)

    def test_category_expression(self):
        for n in (2, 3, 4, 6, 9, 12, 25, 30, 49):
            expected = by_target(n, isqrt(n))
            rows = {p for p, _ in expected if p > 1}
            self.assertEqual(rows, {p for p in range(2, isqrt(n)+1)
                                    if all(p % q for q in range(2, p))})
            middle = group(range(2, n+1))
            for p in rows:
                targets = {v for u, v in expected if u == p}
                self.assertEqual(min(targets), p*p)
                middle += group([p]) * group(targets) * group([p])
            hub = group([1, None])
            frame = hub * middle * hub
            self.assertEqual(frame.sources, set(range(1, n+1)))
            self.assertEqual(frame.sinks, frame.sources)
            self.assertEqual(frame.edges, expected | {(v, u) for u, v in expected})
            self.assertEqual(frame.cost, 2*len(rows) + 2)

    def test_filtration_and_transfer_at_six(self):
        base = by_target(12, 3)
        moved = (base - {(2, 6)}) | {(3, 6)}
        for edges, total, even in ((base, 188, Fraction(14, 47)),
                                   (moved, 182, Fraction(45, 182))):
            d = degrees(12, edges)
            blocks = {x: {i for i in range(1, 13) if d[i] == x} for x in d[1:]}
            self.assertEqual(sum(x*x*len(b) for x, b in blocks.items()), total)
            for m in (1, 2, 3, 5, 6):
                axes = set(range(m, 13, m))
                mass = sum(x*x*len(b & axes) for x, b in blocks.items())
                self.assertEqual(mass, sum(x*x for x in d[m::m]))
                if m == 2:
                    self.assertEqual(Fraction(mass, total), even)

    def test_transfer_multiples_of_twelve(self):
        # Move one edge at each multiple of 12. Count both graph degrees
        # and common neighbors to check the resulting two-walker function.
        for n in range(3, 121):
            old = by_target(n, n)
            new = {(3 if i == 2 and j % 12 == 0 else i, j) for i, j in old}
            self.assertEqual(len(old), len(new))
            a, b = degrees(n, old), degrees(n, new)
            self.assertEqual(a[:2] + a[4:], b[:2] + b[4:])
            self.assertEqual(a[2:4], [n//2, n//3 - n//6])
            self.assertEqual(b[2:4], [a[2] - n//12, a[3] + n//12])
            if n % 12:
                continue
            def shared(edges):
                nbr = [set() for _ in range(n+1)]
                for i, j in edges:
                    nbr[i].add(j)
                    nbr[j].add(i)
                return sum(len(x & y) for x in nbr[1:] for y in nbr[1:])
            self.assertEqual(Fraction(shared(old) - shared(new), n*n), Fraction(1, 24))
            self.assertEqual(24*sum(x*x - y*y for x, y in zip(a, b)), n*n)

    def test_real_exponent_from_integer_observations(self):
        # The star on five vertices has relative degrees 1, 1/4, ..., 1/4.
        # Its value at 3/2 is exactly 3/2. Test the positive partial sums
        # using only integer moments, including cancellation in each B_j.
        d = degrees(5, {(1, i) for i in range(2, 6)})
        moments = [sum(Fraction(x, 4)**k for x in d[1:]) for k in range(2, 67)]
        c, partial = Fraction(1), Fraction(0)
        for j in range(65):
            b = sum((-1)**i * comb(j, i) * moments[i] for i in range(j+1))
            self.assertEqual(b, sum(Fraction(x, 4)**2 * (1-Fraction(x, 4))**j
                                    for x in d[1:]))
            self.assertGreater(b, 0)
            partial += c*b
            c *= Fraction(2*j+1, 2*j+2)
        self.assertTrue(0 < Fraction(3, 2)-partial < Fraction(1, 10**8))

    def test_nested_realization(self):
        # In a single growing graph, an edge x--y is fixed when y arrives.
        weights = [0, 1, Fraction(1, 3), 0, 1, Fraction(2, 7)]
        children = Counter()
        for y in range(2, 257):
            parents = [1]
            for x, w in enumerate(weights[2:], 2):
                if y >= 2**x and int(w*y) > int(w*(y-1)):
                    parents.append(x)
            children.update(parents)
            self.assertLessEqual(len(parents), y.bit_length())
            for x, w in enumerate(weights[2:], 2):
                expected = int(w*y)-int(w*(2**x-1)) if y >= 2**x else 0
                self.assertEqual(children[x], expected)
                self.assertLessEqual(children[x], w*y)

    def test_reciprocal_bounds_enclose_exact_integral_estimates(self):
        for n in (2, 7, 100):
            for k in (2, 3, 5):
                lower, upper = sieve.reciprocal_bounds(n, k)
                partial = sum(Fraction(1, x**k) for x in range(1, n+1))
                left = partial + Fraction(1, (k-1)*(n+1)**(k-1))
                right = partial + Fraction(1, (k-1)*n**(k-1))
                self.assertTrue(0 <= sieve.Q * left - lower < n+1)
                self.assertTrue(0 <= upper - sieve.Q * right < n+1)


if __name__ == "__main__":
    unittest.main()
