# One Prime Sieve, a Family of Zeta Functions

**Pauli Rikula** · Research preprint · 18 December 2026

[Read the paper](paper/sieve-family.pdf) · [LaTeX](paper/sieve-family.tex) · [References](paper/references.bib) · [Proof and evidence map](CLAIM_MAP.md) · [Expected output](expected-output.txt)

Both 2 and 3 divide 6. A sieve can keep either connection and still detect the same primes. Two independent random walkers can tell which connection survived. This repository contains the paper, its numerical checks and the finite Lean proofs. No other repository or data set is needed.

## Where zeta enters

Connect two different labels from 1 to $N$ when one divides the other. Start each walker independently at stationarity, with probability proportional to the vertex degree. At a fixed time, keep the observations where all $k$ walkers agree. Their common label has probability proportional to the $k$th power of its degree.

Before pruning, label $x$ has $\lfloor N/x\rfloor-1$ larger multiples and $\tau(x)-1$ smaller divisors. For fixed $x$, its degree divided by $N$ tends to $1/x$. Page 2 proves that the sum of the powers also converges. For integers $k\ge 2$,

```math
\lim_{N\to\infty}\sum_{x=1}^{N}\left(\frac{d_{N,0}(x)}{N}\right)^k
=\sum_{x=1}^{\infty}\frac{1}{x^k}=\zeta(k).
```

There is a direct measurement. Among agreements, the fraction at label 1 tends to $1/\zeta(k)$. For two walkers this is about **60.79%** on the full graph and **77.83%** after each composite keeps just its least prime divisor in addition to the hub.

| Two walkers | Full graph sum | Source |
| --- | ---: | --- |
| 100 labels | 1.8648 | Exact degree count |
| 1,000 labels | 1.720474 | Exact degree count |
| 10,000 labels | 1.66206398 | Exact degree count |
| 1,000,000 labels | 1.6454476621 | Exact degree count |
| Limit | 1.64493407 | $\zeta(2)=\pi^2/6$, rounded |

## What survives pruning

After 2 claims the even composites, the remaining odd rows greater than 1 keep half their multiples. The hub contributes 1, and row 2 contributes the first term of the scaled odd sum. Page 4 derives

```math
F_1(s)=1+2^{-s}+6^{-s}+10^{-s}+14^{-s}+\cdots
      =1+2^{-s}(1-2^{-s})\zeta(s).
```

Page 5, equations (6)–(8), gives the exact finite sum, the fully pruned series and the limiting walker probabilities. Its weights are the densities of integers first claimed by successive primes. For instance, row 5 gets the multiples of 5 missed by 2 and 3, a fraction $1/15$.

```math
F_\infty(s)=1+\left(\frac{1}{2}\right)^s+\left(\frac{1}{6}\right)^s+
\left(\frac{1}{15}\right)^s+\left(\frac{4}{105}\right)^s+\cdots .
```

For real $s\gt1$ these are generalized Dirichlet series. Page 6 explains the behavior at one. Pages 7–9 characterize the minimum graph constructions and their possible weights. Pages 10–11 compare the two-walker distributions with the full zeta law. Pages 12–13 describe the checks, references and scope.

## Reproduce the results

Use a checkout of this repository, with the working directory at its root. The [verification script](verify_sieve_family.py) uses only the Python standard library. The [manifest](certxiv.json) selects that script. It runs without a network connection, input files or a writable working directory.

```bash
python3 -I -S -B verify_sieve_family.py
python3 -I -S -B -m unittest discover -s tests -v
```

The verifier fails on an incorrect sign, a wrong coefficient or an interval too wide to certify a printed rounding. The [independent tests](tests/test_sieve_family.py) enumerate small graphs, simultaneous walker steps and common divisors. The [workflow](.github/workflows/verify.yml) runs both commands on Python 3.10 and 3.12 and compares every line of the replay against [expected-output.txt](expected-output.txt).

For the finite proofs, install the version in [lean-toolchain](lean-toolchain). There are no external Lean packages. The following command builds the project and replays all 15 modules in the kernel.

```bash
bash check-lean.sh
```

[Zeta.lean](lean/LatticeFiltration/Sieve/Zeta.lean) bounds the finite error between the graph sum and the count of common divisors for every integer power at least two. The paper proves convergence, including the extension to real exponents. The [evidence map](CLAIM_MAP.md) lists the scope of each proof.

To rebuild the paper with a TeX installation including PGFPlots, Latin Modern and Palatino, run

```bash
cd paper
pdflatex -interaction=nonstopmode -halt-on-error sieve-family.tex
pdflatex -interaction=nonstopmode -halt-on-error sieve-family.tex
```

The source embeds its bibliography and plot. The numerical and proof files cited on page 12 are pinned at [a0c8608](https://github.com/kummahiih/prime-sieve-functions/tree/a0c860811523dacd2afd2a0fdf91200dd53c0369).

## Provenance

The graph and sieve modules and the initial numerical verifier were adapted from [the lattice filtration project](https://github.com/kummahiih/python-lattice-filtration-equations/tree/4b9e3290b16d52cb782a0d94b0848a3d5ba06c5d). The [original MIT notice](LICENSE-CODE) accompanies the software. This repository adds the finite zeta comparison, independent tests and a paper-specific replay. The manuscript describes the authorship and use of AI.
