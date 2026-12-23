# Reconstructing Ordered Prime Sieves from Stationary Random-Walk Agreements

**Pauli Rikula** · certXiv 2612.00128 · v4 revision · 23 December 2026

[Read the paper](paper/sieve-family.pdf) · [LaTeX](paper/sieve-family.tex) · [References](paper/references.bib) · [Proof and evidence map](CLAIM_MAP.md) · [Certificate](expected-output.txt)

**Lean 4.34.0** · [Kernel replay](https://github.com/kummahiih/prime-sieve-functions/actions/runs/51405309727/job/158835059644) · [Theorem statements](evidence/declarations.json)

The TCB-0 target covers the named Lean results. The [published v3 record](https://certxiv.org/abs/certxiv:2612.00128v3) concerns the Python replay. A journal tier for v4 requires a separate certXiv replay.

This revision follows the exact decoder through noisy ranks to anonymous sampling. Sections 1–4 and Appendices E–F are on pages 1–12. The supplementary material starts on page 13 and the verification index on page 28.

[Revision notes](v4-review.md) · [Claim mappings](claim-mappings.json) · [Verification index](evidence/index.json) · [Source checks](evidence/SOURCES.md) · [Replay provenance](evidence/provenance.json)

For the known ordered pruning family, can we recover how many primes have acted from the ranked locations where independent stationary walkers agree? **Theorem 1** identifies the stage from the exact limiting law, with known walker count $k\ge2$ and the labels hidden. The answer depends on what is observed.

- With **only an initial segment of ranked non-hub probabilities divided by the hub probability**, a finite stage $r$ requires exactly $r+2$ entries. No finite prefix certifies full pruning.
- The **absolute hub probability** alone distinguishes stages by strict monotonicity (Theorem 2).
- Outside this family even the labelled degrees can coincide for different edge assignments. Change only the parent of 12 from 2 to 3 in one graph and only that of 18 in another. Every labelled degree agrees for every cutoff at least 18.

Theorem 1 assumes exact limiting observations. Theorems 1A and 1B treat corrupted ratios and agreement samples separately. The decoder recovers the processed primes $D$ and the integers $U$ divisible by none of them. Unique factorization then gives the classical identity

```math
\mathcal I(s)=\left(\sum_{n\in U}n^{-s}\right)\prod_{p\in D}(1-p^{-s})^{-1}=\zeta(s),\qquad s\gt1.
```

Initially the sum supplies the whole series. Each pruning step moves one geometric factor from the sum to the product. At full pruning only 1 remains in $U$, and the product is the full Euler product. Among agreements, the limiting fraction at the hub increases strictly with pruning (Theorem 2).

## How much information survives noise?

**Corrupted ratios (Theorem 1A).** Suppose every entry keeps its original rank slot. Allow up to $e$ arbitrary errors and $d$ marked erasures. Write $p$ for the next unprocessed prime and $c=(1-1/p)^k$. If all other raw ratios have relative error at most $\eta<(1-c)/(1+c)$, then exactly $r+2+2e+d$ slots are needed in the worst case to distinguish stage $r$ from every alternative. At that length the tolerance is sharp. For two walkers after 2 and 3 have acted, one arbitrary error costs two extra slots, giving six in total, if $\eta<9/41$.

**Independent samples (Theorem 1B).** Pick a prime $P$ and ask which primes through $P$ have acted. In a batch of independent agreement locations, count how many different locations occur. The batch A, B, A, C, B gives three. Averaging this count over batches and comparing to the known model means achieves the optimal order of sample size, even compared with an observer who reads every integer label. For the limiting law and fixed $k\ge2$ that order is

$$
(P\log P)^{k+1}\log(1/\delta),\qquad 0<\delta\le 1/8.
$$

Here $\delta$ is the maximum error probability. We count accepted independent agreements. The result gives no runtime bound or guarantee for successive observations of a single walk.

**Finite graph (Appendix F).** At 1,000 vertices with two walkers, 262,000 agreements suffice to tell whether neither, just 2, or both 2 and 3 have acted, with less than 5% error. The procedure compares the fourth highest count with the highest. The bound is conservative. [Tests](tests/test_recovery.py) include a smaller graph where the corresponding single statistic for three primes does not separate every stage.

This revision extends the [version 3 sources](https://github.com/kummahiih/prime-sieve-functions/tree/99f171f802abaf054b9f870d349d0d259cf5821d). The [Zenodo deposit](https://doi.org/10.5281/zenodo.25419852) concerns the earlier edition. The statistical proofs are in the paper. The formalized steps and their assumptions are listed in the [evidence map](CLAIM_MAP.md).

## Recovering the primes with two walkers

At a fixed time, condition on the two walkers occupying the same vertex. Rank the positive limiting probabilities of the common vertex from largest to smallest. The hub comes first. Divide the other probabilities by the hub probability and take square roots.

After 2 and 3 have acted, the weights begin with $1/2,1/6,1/15,1/21$. Start with $R=1$. For successive weights $a,c$, test whether $(R-a)/c$ is an integer. If it is, record $R/a$, subtract $a$ from $R$ and advance one place.

| Remaining fraction | Weight | Following weight | Test | Decision |
| ---: | ---: | ---: | ---: | --- |
| 1 | 1/2 | 1/6 | 3 | Record 2 |
| 1/2 | 1/6 | 1/15 | 5 | Record 3 |
| 1/3 | 1/15 | 1/21 | 28/5 | Stop before 5 |

At the first failed test, keep the current weight. Dividing $R$ by each remaining weight gives $5,7,11,13,17,19,23,25,\ldots$. Adjoin 1 to obtain $U$. For example, the reconstruction produces 300 exactly once as $25\cdot 2^2\cdot 3$.

Sections 1–4 state and prove Theorem 1 for any known number of walkers $k\ge 2$. Section 4 shows that exactly $r+2$ initial non-hub ratios are needed to identify a finite stage $r$. No finite prefix of ratios certifies full pruning. It also shows how two distinct parent assignments can give identical labelled degrees.

[Decode.lean](lean/LatticeFiltration/Sieve/Decode.lean) checks the finite recovery rule. [Independent tests](tests/test_decode.py) reconstruct the integers through 257 at 54 stages.

## From edges to a function

In a simple undirected graph on the labels 1 through $N$, join the hub 1 to every other vertex. Each walker chooses a neighbor uniformly. Start the walkers independently at stationarity, so the probability of label $x$ is its degree $d_x$ divided by the total degree $D_N$. At a fixed time, the probability that all $k$ walkers are at $x$ is $(d_x/D_N)^k$. Let $C_k$ mean agreement and let $X$ be the common label. The hub has degree $d_1=N-1$, so equation (1) gives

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

For real $s\gt1$ use the same sum with exponent $s$. Appendix C proves that the exact integer values for $k=2,3,\ldots$ determine this extension within the class of power sums. Section 2 proves that for retained divisibility edges, if each relative degree tends to a limit $w_x$, the limiting function is

```math
F_G(s)=\lim_{N\to\infty}H_{G,N}(s)=\sum_{x\ge1}w_x^s.
```

## What the edges contribute

**Full divisibility (Section 5).** Each label $x$ connects to $\lfloor N/x\rfloor-1$ larger multiples and $\tau(x)-1$ smaller divisors. Its relative degree tends to $1/x$. The resulting sum is $\zeta(s)$. At integer $k\ge2$ this is also the limiting expected number of common divisors of $k$ independent uniform integers. The square rule in the table gives $\zeta(2s)$ by the same count, although it misses composites such as 6.

**Intermediate graphs (Section 6 and Appendix A).** Process the primes in order. At each composite, the first processed prime that divides it keeps its edge and removes the other non-hub edges into that target. Let $W_r$ be the fraction of integers avoiding the first $r$ primes and let $b_i$ be the fraction first claimed by prime $p_i$.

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

For $k$ independent uniform integers from 2 through $N$, the limiting probability that they share a least prime divisor is **exactly** $F_\infty(k)-1$. For two integers this is about **28.48%**. Among two-walker agreements, the fraction at the hub tends to **77.83%** on this graph and **60.79%** on the full graph. Sections 7–8 give the expanded series, the conditional label probabilities and the exact finite correction.

**Other minimum graphs.** Assign each composite to one prime divisor at most $\sqrt N$. If the prime degree fractions converge to $a_p$, the same experiment gives $1+\sum_p a_p^s$. Sections 10–12 construct a continuum of functions at the same minimum cost and characterize which weights are possible. Changing the parent of 6 alone affects the finite experiment. Changing a positive fraction of assignments can change the limiting function.

## Other results in the paper

- **Theorem 3, Section 9.** At full pruning $F_\infty(1)=2$. In the simultaneous limit with fixed $\lambda>0$, $F_r(1+\lambda W_r^2)\to2+1/\lambda$.
- **Theorem 6, Section 12.** The finite capacity inequalities have direct antecedents in [Artstein](https://doi.org/10.1007/BF02762891) and [Alaei et al.](https://doi.org/10.1287/moor.2018.0958). The paper constructs one deterministic assignment for all cutoffs attaining the specified limiting prime degree fractions, with parent $p$ satisfying $p^2\le n$ at each composite $n$.
- **Theorems 7–8, Sections 13–15.** At a fixed cutoff $N$ we allow $p^2\le N$. For $N=10^6$ the optimal two-walker law in that class transfers 64,085 multiples of six from 2 to 3. Section 15 records the two candidate denominators, active-prime sign margins and distance intervals. A single assignment satisfying the stronger square restriction attains both the finite optimum at this cutoff and the limiting optimum.

Section 16 separates the finite Lean statements, their hypotheses, the numerical checks and the written proofs. Section 17 compares the results with earlier work. Appendices A–D cover the lattice, expression cost, moment reconstruction and additional checks. Appendices E and F prove the sampling results for the limiting law and the finite graph respectively.

## Evidence by edition

[Family.lean](lean/LatticeFiltration/Sieve/Family.lean) proves the conditional threshold against all alternatives, including full pruning. [Prefix.lean](lean/LatticeFiltration/Sieve/Prefix.lean) treats arbitrary admissible sets and the scaled relative tolerance. [Batch.lean](lean/LatticeFiltration/Sieve/Batch.lean) proves the nearest-mean decision rule and its weighted risk inequality. Section 16 (pp. 28–30) gives the hypotheses. Appendix E proves the limiting minimax rate in prose.

The historical certXiv TCB-2 sandbox replay covers the v3 Python verifier. The manifest, verifier and expected output in this package are byte-identical to their v3 counterparts. The [local run](evidence/verifier-output.txt) matches that output exactly. The [24 unit tests](evidence/python-tests.txt) and [Lean replay of 26 modules](evidence/lean-replay.txt) check complementary parts of the paper. The journal maintains its own replay status for each edition.

The [claim file](claim-mappings.json) retains all 14 original keys and adds subsidiary statements with their assumptions. Of the 55 claims, 25 each name one fully qualified Lean theorem. The [index](evidence/index.json) associates every claim with a page and source line. Additional finite results are distinguished from direct declarations and logical dependencies. The [Lean catalogue](evidence/declarations.json) gives 63 theorem signatures and 13 supporting definitions, including the decoder input, transition and quota predicates. Generic graph algebra is recorded only as part of the project build.

## Reproduce the results

Use a checkout of this repository, with the working directory at its root. The [verification script](verify_sieve_family.py) uses only the Python standard library. The [manifest](certxiv.json) selects that script. It runs without a network connection, input files or a writable working directory.

```bash
python3 -I -S -B verify_sieve_family.py
python3 -I -S -B -m unittest discover -s tests -v
```

The verifier fails on an incorrect sign, a wrong coefficient or an interval too wide to certify a printed rounding. The [independent tests](tests/test_sieve_family.py) enumerate small graphs, simultaneous walker steps, common neighbors and common divisors. They also test reconstruction of the value at $s=3/2$ from integer powers. The [workflow](.github/workflows/verify.yml) runs both commands on Python 3.10 and 3.12 and compares every line of the replay against [expected-output.txt](expected-output.txt).

For the formal proofs, install the version in [lean-toolchain](lean-toolchain). There are no external Lean packages. The first command builds the project and replays all 26 modules in the kernel. The other commands regenerate the signature catalogue from Lean and validate the paper-specific mappings.

```bash
bash check-lean.sh
python3 -I -S -B evidence/declaration_index.py
python3 -I -S -B evidence/check_index.py
```

[Walk.lean](lean/LatticeFiltration/Sieve/Walk.lean) proves the finite counting identity for a general symmetric graph with a universal hub. It specializes the law to every pruning stage and counts tuples sharing a least prime divisor. [Zeta.lean](lean/LatticeFiltration/Sieve/Zeta.lean) bounds the finite error between the graph sum and the count of common divisors for every integer power at least two. The paper proves convergence, including the extension to real exponents. The [evidence map](CLAIM_MAP.md) lists the scope of each proof.

To rebuild the paper with a TeX installation including PGFPlots, Latin Modern and Palatino, run

```bash
cd paper
pdflatex -interaction=nonstopmode -halt-on-error sieve-family.tex
pdflatex -interaction=nonstopmode -halt-on-error sieve-family.tex
```

The source embeds its bibliography and plot. The [evidence manifest](EVIDENCE.sha256) covers the original contents of this package, including the supplied PDF. Check it before rebuilding the paper, since PDF metadata may vary. Run the following from the repository root to verify the inputs.

```sh
sha256sum -c EVIDENCE.sha256
```

The [version 1 comparison](https://github.com/kummahiih/prime-sieve-functions/compare/03133af32d8eda1e4053cd66fda8486a35d226ea...4bc675451c183bc357579c506cbfe80c48798ca8) shows identical Lean and Python sources at the manuscript and replay revisions. The [version 1 article files](https://github.com/kummahiih/prime-sieve-functions/tree/4bc675451c183bc357579c506cbfe80c48798ca8/paper) remain available. Version 2 adds [Schedule.lean](lean/LatticeFiltration/Sieve/Schedule.lean) and extends the numerical certificate.

## Provenance

The graph and sieve modules and the initial numerical verifier were adapted from [the lattice filtration project](https://github.com/kummahiih/python-lattice-filtration-equations/tree/4b9e3290b16d52cb782a0d94b0848a3d5ba06c5d). The [original MIT notice](LICENSE-CODE) accompanies the software. This repository adds the general walker and least-prime identities, the finite zeta comparison, independent tests and a paper-specific replay. The manuscript describes the authorship and use of AI.
