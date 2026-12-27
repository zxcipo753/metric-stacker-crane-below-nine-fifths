# Deterministic polynomial-time approximation strictly below 9/5 for the symmetric metric Stacker Crane Problem

[Read the preprint](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff)

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
Corresponding author [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)  
December 28, 2026

## Result

The algorithm returns a tour of cost at most
`9/5 − 1/800,000,000 = 1439999999/800000000` times optimum for a single
capacity-one vehicle on a finite symmetric metric. The route is closed.
Each pickup must be followed by its delivery before another load is taken.
The saving over the [1978 guarantee of Frederickson, Hecht, and Kim](https://doi.org/10.1137/0207017)
is small. The optimal polynomial-time approximation ratio remains open.

Let `O` be the optimal cost and `E` the empty travel in an optimal tour.
For positive `O`, the improved long-arc bound is
`O + 2E − E²/(25,600,000 O)`. The saving is positive at `E/O = 2/5`,
where the classical bounds meet. Section 3 explains why discounts are
limited to one departure per component and scale. Section 4 bounds the
weighted number of possible departure locations. Section 5 derives the
ratio, and Section 6 and Appendix A prove polynomial running time.

## Reproduce the finite checks

Run from this directory with Python 3.9 or later and the standard library.
Keep assertions enabled.

```sh
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
```

The script should exit with status 0 and finish with
`Finite checks passed. Analytic ratio: 1439999999/800000000`.

| Test family | Comparisons with enumerated optima |
| --- | ---: |
| Six labeled terminals with off-diagonal distances 1 or 2 | 32,768 |
| Partitions of six occurrences with unit distances between classes | 203 |
| Two-group instances | 3 |
| Seeded line, Manhattan, and shortest-path metrics | 400 |
| Separated zero-length requests | 3 |
| Total | 33,377 |

The first two families overlap on the all-unit metric. The script fixes the
first request and enumerates the other requests in cyclic order. It checks
67,374 assignments against dual certificates, then checks the tree savings,
optimal departures, index sums, parity correction, Euler circuits,
shortcut orders, and ratio. Separate geometric tests include six larger
instances without enumerated optima. The tree simulation exercises 1,319
scale steps, 281 branched cores, 96 cycle cuts, and 102 transitions within
a scale class.

The script uses exact integer and rational arithmetic. Its enumeration
and subset recursion are exponential. The manuscript proves the general
packing inequality, matching algorithm, and approximation guarantee
analytically. The finite tests do not certify those universal claims.

## Build and integrity

Check the supplied files before rebuilding. A fresh PDF can contain a
different creation timestamp.

```sh
shasum -a 256 -c SHA256SUMS.txt
tectonic main.tex
```

The manifest covers the citation file, this README, the PDF, the LaTeX
source, and the verifier. The deposit metadata is separate.
