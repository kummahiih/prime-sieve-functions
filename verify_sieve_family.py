"""Reproduce the finite tables in Reconstructing Ordered Prime Sieves from
Stationary Random-Walk Agreements.

Run with Python 3.12, standard library only. No other project files, network,
floating-point arithmetic or random choices are needed. Fractions handle short
calculations. Integer intervals at scale Q handle the million-label sums.
"""
from array import array
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt


Q = 10**28


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def ceil(a, b):
    return -((-a) // b)


def arctan(q):
    """Enclose arctan(1/q) by consecutive alternating partial sums."""
    lo = sum(Fraction((-1)**j, (2*j + 1) * q**(2*j + 1)) for j in range(32))
    return lo, lo + Fraction(1, 65 * q**65)


def target():
    a, b = arctan(5)
    c, d = arctan(239)
    lo, hi = 16*a - 4*d, 16*b - 4*c  # Machin's identity
    x, y = 6*Q / hi**2, 6*Q / lo**2
    return x.numerator // x.denominator, ceil(y.numerator, y.denominator)


LO, HI = target()  # Q / zeta(2)
check(HI - LO == 1, "zeta enclosure")


def report(label, lower, upper, claimed):
    """Both ends must be strictly inside the rounding bin printed in the paper."""
    places = len(claimed.split(".")[1])
    center = int(claimed.replace(".", "")) * (Q // 10**places)
    radius = Q // (2 * 10**places)
    check(center - radius < lower <= upper < center + radius, label)

    def digits(x):
        return f"{x // Q}.{x % Q:028d}"

    print(label, claimed, "rounded from", f"[{digits(lower)}, {digits(upper)}]")


def graph(n):
    """Full strict divisibility counts and independent first-hit marking."""
    least = array("I", [0]) * (n + 1)
    full = array("I", [0]) * (n + 1)
    primes = []
    for i in range(1, n + 1):
        fresh = i > 1 and not least[i]
        if fresh:
            primes.append(i)
            least[i] = i
        full[i] += n // i - 1
        for j in range(2*i, n + 1, i):
            full[j] += 1
            if fresh and not least[j]:
                least[j] = i
    hits = Counter(least[2:])
    thin = array("I", [0, n - 1])
    thin.extend(hits[i] if least[i] == i else 2 for i in range(2, n + 1))
    check(sum(thin) == 2*(2*n - 2 - len(primes)), "edge count")
    check(all(thin[p] >= thin[q] for p, q in zip(primes, primes[1:])), "degree order")
    return full, thin, least, primes


def stage_edges(n, t, primes):
    """Emit one copy of each undirected edge after all primes through t act."""
    for i in range(1, n + 1):
        forbidden = [q for q in primes if q <= t and q < i]
        for j in range(2*i, n + 1, i):
            if all(j % q for q in forbidden):
                yield i, j


def check_walker(n, edges, d):
    """Push the stationary law through one step, then condition on agreement."""
    check(d[1] == n-1, "universal hub")
    total = sum(d)
    stationary = [Fraction(x, total) for x in d]
    sent = [0] + [stationary[i] / d[i] for i in range(1, n + 1)]
    received = [0] * (n + 1)
    for i, j in edges:
        received[j] += sent[i]
        received[i] += sent[j]
    check(received == stationary, "stationary uniform-neighbor step")
    for k in (2, 3, 5):
        joint = [p**k for p in received]
        agree = sum(joint)
        numerator = sum(x**k for x in d)
        check(agree == Fraction(numerator, total**k), "agreement probability")
        check(all(p / agree == Fraction(x**k, numerator)
                  for p, x in zip(joint, d)), "conditional label law")
        check(agree / joint[1] == Fraction(numerator, (n-1)**k),
              "reciprocal conditional hub probability")


def check_common_neighbors():
    """Compare the same experiment on five graphs, by direct tuple counts."""
    n = 15
    _, _, _, primes = graph(n)
    pruned = set(stage_edges(n, n, primes))
    # Row x > 1 in the last graph connects to the multiples of x squared.
    # Its outgoing density is 1/x^2. The hub still connects to everyone.
    squares = {(x, y) for x in range(1, n+1) for y in range(x+1, n+1)
               if y % (x*x) == 0}
    variants = ((set(stage_edges(n, 0, primes)), 382),
                (set(stage_edges(n, 2, primes)), 298),
                (pruned, 290),
                ((pruned - {(2, 6)}) | {(3, 6)}, 284),
                (squares, 240))
    for edges, expected in variants:
        neighbors = [set() for _ in range(n + 1)]
        for i, j in edges:
            neighbors[i].add(j)
            neighbors[j].add(i)
        d = list(map(len, neighbors))
        check_walker(n, edges, d)
        for k in (2, 3):
            # Uniform integers, independently drawn with replacement.
            count = sum(len(set.intersection(*sample))
                        for sample in product(neighbors[1:], repeat=k))
            check(count == sum(x**k for x in d), "common neighborhoods")
            if k == 2:
                check(count == expected, "two-walker comparison at N=15")
    print("N=15 common-neighbor totals for full, after 2, least prime,",
          "transfer at 6 and square rows:", *(v for _, v in variants))


def check_common_prime():
    """Count tuples with equal least prime divisor in [2,n] directly."""
    for n in range(2, 13):
        _, d, least, primes = graph(n)
        for k in (2, 3):
            same = sum(len(set(sample)) == 1 for sample in product(least[2:], repeat=k))
            prob = Fraction(same, (n-1)**k)
            check(same == sum(d[p]**k for p in primes), "shared least prime")
            correction = (n-1-len(primes)) * Fraction(2, n-1)**k
            reciprocal = Fraction(sum(x**k for x in d), d[1]**k)
            check(reciprocal == 1 + prob + correction, "pruned hub identity")
            if n == 12 and k == 2:
                check((prob, correction, reciprocal) ==
                      (Fraction(43, 121), Fraction(24, 121), Fraction(188, 121)),
                      "twelve-label common-prime example")
                print("N=12 pruned reciprocal hub probability:",
                      "1 +", prob, "+", correction, "=", reciprocal)


def check_edges():
    tau = [sum(x % j == 0 for j in range(1, x + 1)) for x in range(201)]
    for n in range(2, 201):
        full, thin, least, primes = graph(n)
        for x in range(1, n + 1):
            check(full[x] == n // x + tau[x] - 2, "multiples plus divisors")
            check(abs(x*full[x] - n) <= x*tau[x], "reciprocal weight error")
        previous = full
        for t in (0, 2, 3, 5, 7, n):
            if t > n:
                continue
            d = [0] * (n + 1)
            edges = set(stage_edges(n, t, primes))
            expected = {(i, j) for i in range(1, n + 1) for j in range(2*i, n + 1, i)
                        if i == 1 or least[j] == i or least[j] > t}
            check(edges == expected, "row rule")
            for i, j in edges:
                d[i] += 1
                d[j] += 1
            check(all(x <= y for x, y in zip(d, previous)), "nesting")
            if t == 0:
                check(d == list(full), "full graph")
            if t == n:
                check(d == list(thin), "pruned graph")
            if t in (0, 2, n):
                check_walker(n, edges, d)
            previous = d
        if n == 12:
            check(sum(x*x for x in full) == 258 and sum(x*x for x in thin) == 188,
                  "twelve labels")
            check(Counter(thin[1:]) == {11: 1, 6: 1, 2: 7, 1: 3},
                  "finite power sum on twelve labels")
            check(Fraction(thin[2]**2, 188) == Fraction(9, 47),
                  "conditional mass at 2 before transfer")
            thin[2] -= 1
            thin[3] += 1
            check(sum(x*x for x in thin) == 182, "transfer at twelve")
            check(Fraction(thin[2]**2, 182) == Fraction(25, 182),
                  "conditional mass at 2 after transfer")
    print("Selected stages at every N from 2 through 200 passed.")
    print("Full degree formula, stationarity and conditional laws for k=2,3,5 passed.")


def reciprocal_bounds(n, k):
    """Bound Q*zeta(k) without pi, using the decreasing function x**(-k)."""
    partial = sum(Q // i**k for i in range(1, n + 1))
    # Each rounded-down term loses less than one unit. The missing terms
    # lie between the integrals starting at n+1 and n, respectively.
    return (partial + Q // ((k-1)*(n+1)**(k-1)),
            partial + n + ceil(Q, (k-1)*n**(k-1)))


def check_zeta(full):
    """Check four finite cutoffs. The proof of convergence is in the paper."""
    rows = ((100, "1.8648"), (1000, "1.720474"),
            (10000, "1.66206398"), (1000000, "1.6454476621"))
    check(len(full) == rows[-1][0] + 1, "largest unpruned cutoff")
    previous = {}
    for n, decimal in rows:
        d = full if n == rows[-1][0] else graph(n)[0]
        for k in (2, 3, 5):
            a, b = reciprocal_bounds(n, k)
            num = Q * sum(x**k for x in d)
            den = n**k
            lo, hi = num // den, ceil(num, den)
            if k == 2:
                check(Fraction(num, den * Q) == Fraction(decimal), "exact graph sum")
                check(a <= Q**2 // HI <= ceil(Q**2, LO) <= b, "Basel identity enclosure")
                print(f"Z_{{{n},0}}(2) = {decimal} exactly")
            # Compare disjoint absolute-error intervals, not rounded decimals.
            lower = max(0, lo - b, a - hi)
            upper = max(hi - a, b - lo)
            if k in previous:
                check(upper < previous[k], "shrinking zeta errors at sampled cutoffs")
            previous[k] = lower
    print("The sampled unpruned sums approach zeta(k) for k=2,3,5.")


def check_pruned_series():
    """Count first strikes in a whole period, independently of the product."""
    ps = (2, 3, 5, 7, 11, 13, 17)
    expected = (Fraction(1, 2), Fraction(1, 6), Fraction(1, 15),
                Fraction(4, 105), Fraction(8, 385), Fraction(16, 1001),
                Fraction(192, 17017))
    period = 1
    for p in ps:
        period *= p
    counts = Counter()
    for n in range(1, period+1):
        for p in ps:
            if n % p == 0:
                counts[p] += 1
                break
    fractions = tuple(Fraction(counts[p], period) for p in ps)
    check(fractions == expected, "printed least-prime series")
    remaining = Fraction(1)
    for p, b in zip(ps, fractions):
        check(b == remaining/p, "survivor density divided by prime")
        remaining -= b
    check(remaining == Fraction(period - sum(counts.values()), period),
          "unassigned residue classes")
    print("First seven least-prime densities in a period of", period,
          "integers:", *(str(b) for b in fractions))


def check_capacity():
    """All partial allocations versus every row-subset inequality on [25,36)."""
    rows = (2, 3, 5)
    block = range(25, 36)
    possible = {(0, 0, 0)}
    for n in block:
        # Keep the option of leaving n unused. Each new tuple assigns it once.
        extra = {tuple(a + (i == j) for j, a in enumerate(v))
                 for v in possible for i, p in enumerate(rows) if n % p == 0}
        possible.update(extra)
    capacities = {}
    for mask in range(1, 1 << len(rows)):
        subset = tuple(i for i in range(len(rows)) if mask & (1 << i))
        capacities[subset] = sum(any(n % rows[i] == 0 for i in subset) for n in block)
    bounded = {v for v in product(range(len(block) + 1), repeat=len(rows))
               if all(sum(v[i] for i in subset) <= count
                      for subset, count in capacities.items())}
    check(bounded == possible and len(bounded) == 84, "row inequalities versus explicit partial allocations")
    print("Feasible quota vectors on [25,36)", len(bounded))


def stages(primes):
    # r -> (last prime, F_r(2) rounded to 8 places)
    expected = {0: (0, "1.64493407"), 1: (2, "1.30842514"),
                2: (3, "1.28851363"), 3: (5, "1.28597389"),
                10: (29, "1.28484666"), 100: (541, "1.28479808")}
    w = fixed = euler = Fraction(1)
    for r, p in enumerate([0] + primes[:max(expected)]):
        if r:
            fixed += (w/p)**2
            w *= Fraction(p-1, p)
            euler *= 1 - Fraction(1, p*p)
        if r in expected:
            last, printed = expected[r]
            check(p == last, "last prime")
            a, b = fixed - w*w, w*w*euler
            lo, hi = Q*a + b*Q**2/HI, Q*a + b*Q**2/LO
            report(f"F_{r}(2)", lo // 1, ceil(hi, 1), printed)


def candidate_signs(d, z, active, two_positive):
    """Enclose R_x = (x d_x)^2 - q Z in outward-rounded integer units.

    P(x) - q/x^2 = R_x / (x^2 Z). Report the smallest absolute residual
    on the active primes and the largest signed residual among p >= 3.
    """
    def residual(x):
        square = (x*d[x])**2
        return square - ceil(HI*z, Q), square - LO*z//Q

    hub = residual(1)
    check(hub[0] > 0, "positive hub excess")
    bounds = {p: residual(p) for p in active}
    for p, (lower, upper) in bounds.items():
        check(lower > 0 if p == 2 and two_positive else upper < 0,
              f"candidate residual sign at {p}")
    # All bounds have the same shift -qZ. Check the separation as well
    # as the signs, so the two reported extrema have explicit witnesses.
    other = max(p*d[p] for p in active if p >= 3)
    check(other == 3*d[3], "largest residual among active primes above two")
    two = bounds[2]
    margin = tuple(sorted(map(abs, two)))
    check(margin[1] < -bounds[3][1], "smallest absolute active residual at two")
    return hub, two, bounds[3], margin


def tv(label, d, total, printed):
    """Sum only positive excesses. The target tail has no positive excess."""
    z = sum(x*x for x in d)
    check(z == total, f"{label} sum of squares")
    lo = hi = 0
    for i in range(1, len(d)):
        a = Q * d[i]**2
        lo += max(0, a // z - ceil(HI, i*i))
        hi += max(0, ceil(a, z) - LO // (i*i))
    report(label, lo, hi, printed)
    return lo, hi


def crossing(z, q):
    """Bracket 4*x^2 = q*M(x) with x, z, q all scaled by Q."""
    def below(m):
        # mass = 18 * Q^2 * M(m/Q)
        mass = 18*Q*z - 5*Q*Q + 18*m*m + 2*(2*Q - 3*m)**2
        return 72*m*m*Q < q*mass

    lo, hi = 2*Q // 5, Q // 2
    check(below(lo) and not below(hi), "crossing bracket")
    while hi - lo > 1:
        m = (lo + hi) // 2
        if below(m):
            lo = m
        else:
            hi = m
    return lo, hi


def limits(primes, n):
    wl = wh = lo = hi = Q
    for p in primes:
        lo += wl*wl // (Q*p*p)
        hi += ceil(wh*wh, Q*p*p)
        wl = wl*(p-1) // p
        wh = ceil(wh*(p-1), p)
    # Bound the missing primes by the integral of 1/t^2 from n to infinity.
    hi += ceil(wh*wh, Q*n)
    report("F_infinity(2)", lo, hi, "1.28479768")
    a, b = Q**2 // hi, ceil(Q**2, lo)
    report("Pruned agreement probability", lo // 16, ceil(hi, 16), "0.08029986")
    for x, den, printed in ((1, 1, "0.77833266"), (2, 2, "0.19458317"),
                            (3, 6, "0.02162035"), (5, 15, "0.00345926")):
        # The limiting weight at x is 1/den before squaring.
        report(f"Pruned conditional probability at {x}",
               a // den**2, ceil(b, den**2), printed)
    report("Limiting distance", 5*(a-HI) // 4, ceil(5*(b-LO), 4), "0.21300695")
    xl = crossing(lo, LO)[0]
    xh = crossing(hi, HI)[1]
    report("Limiting row 2", xl, xh, "0.435913915")
    # beta = 6*(1/2 - x_*). The first multiple of 6 stays with 2.
    # The cumulative transfer count through n is floor(beta*floor(n/6)).
    beta_lo, beta_hi = 3*Q - 6*xh, 3*Q - 6*xl
    check(0 < beta_lo <= beta_hi < Q, "valid transfer fraction")
    count = n // 6
    lower, upper = count*beta_lo, count*beta_hi
    check(64085*Q < lower <= upper < 64086*Q, "all-cutoff transfer at one million")
    scale = 10**5
    left, right = lower*scale // Q, ceil(upper*scale, Q)
    print(f"{count}*beta in [{left//scale}.{left%scale:05d}, "
          f"{right//scale}.{right%scale:05d}], floor 64085")
    report("Limiting minimum", LO*Q**2 // (4*xh*xh) - HI,
           ceil(HI*Q**2, 4*xl*xl) - LO, "0.19188883")



def recovery_check():
    """Anonymous rank and occupancy examples with exact rational arithmetic."""
    n = 1000
    full, thin, _, primes = graph(n)
    total = sum(d*d for d in full)
    ranks = []
    for t in (0, 2, 3):
        deg = [0]*(n+1)
        for i,j in stage_edges(n, t, primes[:2]):
            deg[i] += 1
            deg[j] += 1
        ranks.append(sorted(deg, reverse=True)[3])
    ranks.append(sorted(thin, reverse=True)[3])
    check(ranks == [251,100,67,67] and total == 1720474, "fourth degree")
    gap = min(a-b for a,b in zip(ranks[:2],ranks[1:3]))
    u = Fraction(262000*gap**2,16*total)
    term = s = Fraction(1)
    for i in range(1,18):
        term *= u/i
        s += term
    check(s*ranks[-1]**2 > 80*total, "exponential tail upper bound")
    print("N=1000 fourth degrees (initial, after 2, after 3, final)", *ranks)
    print("262000 independent agreements, worst-case error < 1/20 (degree-17 exponential certificate)")
    for k in (2,3,4):
        for L in (2,5,11):
            n = 100
            _, _, _, primes = graph(n)
            means = []
            for t in (0,2,3,5,7):
                deg = [0]*(n+1)
                for i,j in stage_edges(n,t,primes[:4]):
                    deg[i] += 1
                    deg[j] += 1
                den = sum(d**k for d in deg)
                means.append(sum(1-(1-Fraction(d**k,den))**L for d in deg))
            check(all(a>b for a,b in zip(means,means[1:])), "small occupancy example")
    print("Finite illustration at N=100: occupancy means decrease for k=2,3,4 and batches of 2,5,11")


def main():
    recovery_check()
    check_edges()
    check_common_neighbors()
    check_common_prime()
    check_pruned_series()
    check_capacity()
    n = 1_000_000
    full, thin, least, primes = graph(n)
    check_zeta(full)
    active = [p for p in primes if p*p <= n]
    check(len(active) == 168 and 1009 in primes and 1009**2 > n, "product witnesses")
    check(Fraction(n-1, sum(thin)) == Fraction(15873, 61000), "one walker")
    check(tuple(thin[1:4]) == (999999, 500000, 166667), "initial degrees")
    stages(primes)
    tv("Full or original waits", full, 1645447662100, "0.000307416841")
    tv("Least prime", thin, 1284801773036, "0.213003194672")
    print(f"q = 6/pi^2 in [{LO}, {HI}] / {Q}")
    print(f"R(x) = (x*d[x])^2 - q*Z, active primes checked per candidate {len(active)}")
    fixed = sum(x*x for x in thin) - thin[2]**2 - thin[3]**2
    print("Fixed squared-degree contribution outside 2 and 3", fixed)
    candidates = []
    for m, z, printed in ((435914, 1250291846552, "0.191885504205"),
                          (435915, 1250292256876, "0.191885441815")):
        change = thin[2] - m
        check(6*change <= n and all(least[6*j] == 2 for j in range(1, change + 1)),
              "transfer feasible")
        v = thin[:]
        v[2] -= change
        v[3] += change
        check(all(v[p] >= v[q] for p, q in zip(primes, primes[1:])), "sorted candidate")
        check(z == fixed + m*m + (666667-m)**2, "capped denominator")
        hub, two, rest, margin = candidate_signs(v, z, active, m == 435915)
        print(f"Move {change} d[2]={m} d[3]={v[3]} Z={z}")
        print(f"  R(1) in {list(hub)}, R(2) in {list(two)}")
        print(f"  max R(p) over active p>=3 at 3 in {list(rest)}")
        print(f"  min |R(p)| over active primes at 2 in {list(margin)}")
        interval = tv(f"Move {change}", v, z, printed)
        candidates.append(interval)
    check(n // 3 < 435915 and candidates[1][1] < candidates[0][0], "strict winner")
    report("Exact reciprocal waits", Q - sum(ceil(HI, i*i) for i in range(1, n + 1)),
           Q - sum(LO // (i*i) for i in range(1, n + 1)), "0.000000607927")
    limits(primes, n)
    print("All enclosures and sign tests passed.")


if __name__ == "__main__":
    main()
