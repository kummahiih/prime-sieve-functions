# Source checks and statistical comparisons

These notes paraphrase the source statements. Page numbers refer to the printed editions. The author copies and scan links below give direct access to the relevant pages. The [machine-readable records](references.json) use the same keys as the [BibTeX file](../paper/references.bib) and embedded bibliography.

## lichtman

J. D. Lichtman and C. Pomerance, The Erdős conjecture for primitive sets. Proceedings of the American Mathematical Society, Series B 6 (2019), 1–14. [DOI 10.1090/bproc/40](https://doi.org/10.1090/bproc/40)

Printed p. 3 defines g(a) and identifies its density interpretation. On p. 4, §2, Remark 2.3 gives the unnumbered finite sum over primes.

For a prime p, the density of integers having least prime factor p is g(p) = (1/p) ∏_{q<p}(1−1/q), with q prime. The sum through a prime cutoff r is 1−∏_{p≤r}(1−1/p). The finite sum is the display in the remark. Equation (2.3) concerns the tail beyond 2.

**Use in this paper**

Sections 5, 7 and 17 use this density and telescoping identity. The graph normalization, agreement probabilities and statistical experiment are derived in the manuscript.

[Definition and density, p. 3](https://math.dartmouth.edu/~carlp/bproc40.pdf#page=3) · [Remark 2.3, p. 4](https://math.dartmouth.edu/~carlp/bproc40.pdf#page=4)

## alaei

S. Alaei, H. Fu, N. Haghpanah, J. Hartline and A. Malekian, Efficient computation of optimal auctions via reduced forms. Mathematics of Operations Research 44(3) (2019), 1058–1086. [DOI 10.1287/moor.2018.0958](https://doi.org/10.1287/moor.2018.0958)

Use the final journal numbering. Definition 2 on p. 1067 supplies the normalization. Proposition 6 on p. 1070 gives the vertex increments. Section 5.3.2 starts on p. 1070 with Definition 5. Theorem 3, equation (2), Definition 6 and Theorem 4 are on p. 1071.

Multiplying an interim allocation by type probability gives its ex ante coordinate. Feasibility is described by subset sums bounded by the expected rank. For supply one, activate each prime independently with probability 1/p, assigning zero to inactive types. The expected rank on S is the probability of at least one active type, 1−∏_{p∈S}(1−1/p). At a priority vertex the increments are the probabilities of being first active in the specified order.

**Use in this paper**

Sections 10 and 17 specialize the finite feasibility and implementation results. The deterministic choice on all integers, the bound p²≤n and the simultaneous density construction in Section 12 require the separate block argument.

[Definition 2, printed p. 1067](https://nimahaghpanah.com/pdfs/reducedforms.pdf#page=11) · [Proposition 6 and Definition 5, p. 1070](https://nimahaghpanah.com/pdfs/reducedforms.pdf#page=14) · [Theorems 3 and 4, p. 1071](https://nimahaghpanah.com/pdfs/reducedforms.pdf#page=15)

## coding

R. J. McEliece, The Theory of Information and Coding, 2nd edition. Cambridge University Press (2002). [DOI 10.1017/CBO9780511606267](https://doi.org/10.1017/CBO9780511606267)

Chapter 9, §9.7, printed p. 267, Theorem 9.11. The linked chapter scan has its own page numbering.

For minimum Hamming distance D, d marked erasures and e arbitrary errors can be corrected if d+2e≤D−1. This is the sufficient direction used in counting conflicting positions.

**Use in this paper**

Section 4.2 proves the distance of the sieve prefixes, constructs ambiguous reports at the shorter length and computes the sharp relative tolerance. Those conclusions require the stage comparison. The citation supplies the standard sufficient criterion only.

[Theorem 9.11, printed p. 267](https://people.cs.dm.unipi.it/gianni/TC%26C/RS3.pdf#page=38)

## dlmf

National Institute of Standards and Technology, Digital Library of Mathematical Functions. [DOI 10.18434/M3167](https://doi.org/10.18434/M3167)

The DOI identifies the NIST resource. The edition consulted is release 1.2.9 of 15 December 2026. Each equation link identifies the precise statement on the NIST site.

Equation 25.2.1 defines the Dirichlet series, 25.2.4 gives the Laurent expansion and residue one, 25.6.1 includes ζ(2)=π²/6, 27.2.3 gives π(x)∼x/log x, and 27.4.3 gives the Euler product for ζ.

**Use in this paper**

Sections 3, 5, 6, 9 and 13, Appendices D and E. Use the institutional resource DOI and host when matching this entry. A meeting abstract with a similar title is a different work. This file records the intended association for v4. The journal controls registry matching.

[US government catalogue](https://catalog.data.gov/dataset/digital-library-of-mathematical-functions) · [Release and citation](https://dlmf.nist.gov/help/cite) · [25.2.1](https://dlmf.nist.gov/25.2.E1) · [25.2.4](https://dlmf.nist.gov/25.2.E4) · [25.6.1](https://dlmf.nist.gov/25.6.E1) · [27.2.3](https://dlmf.nist.gov/27.2.E3) · [27.4.3](https://dlmf.nist.gov/27.4.E3)


## Scope of the slope convention

Section A defines slope as log covolume per rank. Grayson supplies background on semistability. The argument for these orthogonal blocks uses the integral minor bound in the paper.

## Statistical comparisons in Section 17

- [Diakonikolas, Gouleakis, Peebles and Price, ICALP 2018, p. 41:8](https://drops.dagstuhl.de/storage/00lipics/lipics-vol107-icalp2018/LIPIcs.ICALP.2018.41/LIPIcs.ICALP.2018.41.pdf#page=8) use empirical total variation for testing uniformity on a finite alphabet. If the batch size L is at most the alphabet size n, every observed symbol has empirical mass at least 1/n. The deficit is exactly the missing fraction (n−K)/n. The comparison explains what the two statistics have in common.
- [Pensia, Jog and Loh, The Sample Complexity of Simple Binary Hypothesis Testing](https://arxiv.org/abs/2403.16981) study two specified distributions and error constraints. The last two stages in Appendix E.5 give such a pair. The upper bound must work at all stages with the same batch size and only the retained counts.
