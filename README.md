# The Riemann Zeta Function as an Invariant of Ordered Prime Sieve Pruning

**Pauli Rikula** · 18 December 2026

[Read the paper](paper/sieve-family.pdf) · [LaTeX](paper/sieve-family.tex) · [References](paper/references.bib) · [Proof and evidence map](CLAIM_MAP.md) · [Expected output](expected-output.txt)

**Theorem 1** reconstructs the Riemann zeta series at every stage of pruning the divisibility graph in increasing prime order. For a known number of independent stationary walkers (at least two), one exact limiting distribution of agreement locations suffices. The vertex labels and the number of primes processed can both be hidden.

The rule recovers the set $D$ of processed primes and the set $U$ of positive integers with no prime divisor in $D$. Every positive integer factors uniquely into an element of $U$ and powers of primes in $D$. This gives the invariant in equation (1).

```math
\mathcal I(s)=\left(\sum_{n\in U}n^{-s}\right)\prod_{p\in D}(1-p^{-s})^{-1}=\zeta(s),\qquad s\gt1.
```

Initially the sum supplies the whole series. Each pruning step moves one geometric factor from the sum to the product. At full pruning only 1 remains in $U$, and the product is the full Euler product. Among agreements, the limiting fraction at the hub increases strictly with pruning (Theorem 2).

## Recovering the primes with two walkers

At a fixed time, condition on the two walkers occupying the same vertex. Rank the positive limiting probabilities of the common vertex from largest to smallest. The hub comes first. Divide the other probabilities by the hub probability and take square roots.

After 2 and 3 have acted, the weights begin with $1/2,1/6,1/15,1/21$. Start with $R=1$. For successive weights $a,c$, test whether $(R-a)/c$ is an integer. If it is, record $R/a$, subtract $a$ from $R$ and advance one place.

| Remaining fraction | Weight | Following weight | Test | Decision |
| ---: | ---: | ---: | ---: | --- |
| 1 | 1/2 | 1/6 | 3 | Record 2 |
| 1/2 | 1/6 | 1/15 | 5 | Record 3 |
| 1/3 | 1/15 | 1/21 | 28/5 | Stop before 5 |

At the first failed test, keep the current weight. Dividing $R$ by each remaining weight gives $5,7,11,13,17,19,23,25,\ldots$. Adjoin 1 to obtain $U$. For example, the reconstruction produces 300 exactly once as $25\cdot 2^2\cdot 3$.

Sections 1–3 state and prove Theorem 1 for any known number of walkers $k\ge 2$. Section 4 shows that exactly $r+2$ initial non-hub ratios are needed to identify a finite stage $r$. No finite prefix of ratios certifies full pruning. The section also recovers the weights from all integer moments and shows how a different assignment of composites can defeat the rule.

[Decode.lean](lean/LatticeFiltration/Sieve/Decode.lean) checks the finite recovery rule. [Independent tests](tests/test_decode.py) reconstruct the integers through 257 at 54 stages.

## From edges to a function

In a simple undirected graph on the labels 1 through $N$, join the hub 1 to every other vertex. Each walker chooses a neighbor uniformly. Start the walkers independently at stationarity, so the probability of label $x$ is its degree $d_x$ divided by the total degree $D_N$. At a fixed time, the probability that all $k$ walkers are at $x$ is $(d_x/D_N)^k$. Let $C_k$ mean agreement and let $X$ be the common label. The hub has degree $d_1=N-1$, so equation (2) gives

```math
H_{G,N}(k)=\frac{1}{\Pr(X=1\mid C_k)}
=\sum_{x=1}^N\left(\frac{d_x}{N-1}\right)^k.
```

Here are five results from **the same experiment** on 15 labels. Each edge rule below retains the hub. The last column is also the expected number of common neighbors of two independent uniform labels, sampled with replacement.

| Edges beyond the hub | Sum of squared degrees | Reciprocal hub fraction | Expected common neighbors |
| --- | ---: | ---: | ---: |
| All proper divisibility edges | 382 | 382/196 | 382/225 |
| Give the even composites to 2, leave odd targets unchanged | 298 | 298/196 | 298/225 |
| Give each composite to its least prime divisor | 290 | 290/196 | 290/225 |
| Use least prime divisors except for 6, assigned to 3 | 284 | 284/196 | 284/225 |
| Join $x$ to larger $y$ when $x^2\mid y$ | 240 | 240/196 | 240/225 |

For real $s\gt1$ use the same sum with exponent $s$. Section 16 proves that the exact integer values for $k=2,3,\ldots$ determine this extension within the class of power sums. Section 2 proves that for retained divisibility edges, if each relative degree tends to a limit $w_x$, the limiting function is

```math
F_G(s)=\lim_{N\to\infty}H_{G,N}(s)=\sum_{x\ge1}w_x^s.
```

## What the edges contribute

**Full divisibility (Section 5).** Each label $x$ connects to $\lfloor N/x\rfloor-1$ larger multiples and $\tau(x)-1$ smaller divisors. Its relative degree tends to $1/x$. The resulting sum is $\zeta(s)$. At integer $k\ge2$ this is also the limiting expected number of common divisors of $k$ independent uniform integers. The square rule in the table gives $\zeta(2s)$ by the same count, although it misses composites such as 6.

**Intermediate graphs (Sections 6–7).** Process the primes in order. At each composite, the first processed prime that divides it keeps its edge and removes the other non-hub edges into that target. Let $W_r$ be the fraction of integers avoiding the first $r$ primes and let $b_i$ be the fraction first claimed by prime $p_i$.

```math
W_0=1,\qquad W_r=\prod_{i\le r}(1-1/p_i),\qquad b_i=W_{i-1}/p_i.
```

Each processed prime contributes its own density. An unprocessed label $x\gt1$ avoiding the first $r$ primes retains the fraction $W_r$ of its multiples. Write $R_r$ for the set of these labels. All other non-hub rows have zero limiting weight. Counting the edges gives

```math
F_r(s)=1+\sum_{i\le r}b_i^s+\sum_{x\in R_r}(W_r/x)^s.
```

For example, after processing 2 the surviving odd rows have weights $1/6,1/10,1/14,\ldots$. Only after deriving the series do we use the Euler product to rewrite it.

```math
F_1(s)=1+2^{-s}+6^{-s}+10^{-s}+14^{-s}+\cdots
      =1+2^{-s}(1-2^{-s})\zeta(s).
```

**Least-prime graph.** Keep just one non-hub parent per composite, its least prime divisor. A prime has one edge to the hub and one per composite it claims. This counts every integer having that least prime, including the prime itself. Composite vertices have degree two, and their combined contribution vanishes for $s\gt1$. Thus

```math
F_\infty(s)=1+\sum_{i\ge1} b_i^s
=1+\left(\frac12\right)^s+\left(\frac16\right)^s+
\left(\frac1{15}\right)^s+\left(\frac4{105}\right)^s+\cdots .
```

For $k$ independent uniform integers from 2 through $N$, the limiting probability that they share a least prime divisor is **exactly** $F_\infty(k)-1$. For two integers this is about **28.48%**. Among two-walker agreements, the fraction at the hub tends to **77.83%** on this graph and **60.79%** on the full graph. Sections 8–9 give the expanded series, the conditional label probabilities and the exact finite correction.

**Other minimum graphs.** Assign each composite to one prime divisor at most $\sqrt N$. If the prime degree fractions converge to $a_p$, the same experiment gives $1+\sum_p a_p^s$. Sections 11–13 construct a continuum of functions at the same minimum cost and characterize which weights are possible. Changing the parent of 6 alone affects the finite experiment. Changing a positive fraction of assignments can change the limiting function.

Section 10 examines the behavior at $s=1$. Sections 14–15 find the closest two-walker distribution to the full zeta law in the stated class. Section 16 constructs graphs realizing general power sums. Sections 17–18 explain the scope of the checks and the relation to previous work.

## Reproduce the results

Use a checkout of this repository, with the working directory at its root. The [verification script](verify_sieve_family.py) uses only the Python standard library. The [manifest](certxiv.json) selects that script. It runs without a network connection, input files or a writable working directory.

```bash
python3 -I -S -B verify_sieve_family.py
python3 -I -S -B -m unittest discover -s tests -v
```

The verifier fails on an incorrect sign, a wrong coefficient or an interval too wide to certify a printed rounding. The [independent tests](tests/test_sieve_family.py) enumerate small graphs, simultaneous walker steps, common neighbors and common divisors. They also test reconstruction of the value at $s=3/2$ from integer powers. The [workflow](.github/workflows/verify.yml) runs both commands on Python 3.10 and 3.12 and compares every line of the replay against [expected-output.txt](expected-output.txt).

For the finite proofs, install the version in [lean-toolchain](lean-toolchain). There are no external Lean packages. The following command builds the project and replays all 17 modules in the kernel.

```bash
bash check-lean.sh
```

[Walk.lean](lean/LatticeFiltration/Sieve/Walk.lean) proves the finite counting identity for a general symmetric graph with a universal hub. It specializes the law to every pruning stage and counts tuples sharing a least prime divisor. [Zeta.lean](lean/LatticeFiltration/Sieve/Zeta.lean) bounds the finite error between the graph sum and the count of common divisors for every integer power at least two. The paper proves convergence, including the extension to real exponents. The [evidence map](CLAIM_MAP.md) lists the scope of each proof.

To rebuild the paper with a TeX installation including PGFPlots, Latin Modern and Palatino, run

```bash
cd paper
pdflatex -interaction=nonstopmode -halt-on-error sieve-family.tex
pdflatex -interaction=nonstopmode -halt-on-error sieve-family.tex
```

The source embeds its bibliography and plot. The numerical and proof files cited on page 17 are pinned at [03133af](https://github.com/kummahiih/prime-sieve-functions/tree/03133af32d8eda1e4053cd66fda8486a35d226ea).

## Provenance

The graph and sieve modules and the initial numerical verifier were adapted from [the lattice filtration project](https://github.com/kummahiih/python-lattice-filtration-equations/tree/4b9e3290b16d52cb782a0d94b0848a3d5ba06c5d). The [original MIT notice](LICENSE-CODE) accompanies the software. This repository adds the general walker and least-prime identities, the finite zeta comparison, independent tests and a paper-specific replay. The manuscript describes the authorship and use of AI.
