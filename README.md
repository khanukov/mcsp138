# Proper one-pass search-MCSP with a linear number of circuit selections

**Preprint 0.2.0** · [PDF](paper.pdf) · [Source](paper.typ) · [Verification ledger](AUDIT.md) · [Archival notes](ZENODO.md)

A bounded circuit matching the prefix can serve as both a predictor and a succinct record of all earlier bits. Ordering descriptions lexicographically by their truth tables lets us control the number of replacements. The randomized selector uses nested buckets of a single Toeplitz hash. The deterministic selector uses small-set covers and a powered gap test.

For L-bit descriptions, set B = 3L + 1. In the formal one-bit query model:

| Algorithm | Attempts or selections | Decision calls |
|---|---:|---:|
| Deterministic | ≤ B | ≤ (2L + 1)B + 1 |
| Las Vegas | mean ≤ 32B/3 | mean ≤ 1 + (2L + 3)32B/3 |

A cap of 32B attempts yields timeout probability at most 1/3. Every completed answer is exact. The development verifies this for the circuit format in the paper, with a fixed-length truth table. It establishes no complexity-class separation.

## Read the verified statements

Start at [Median/Main.lean](Median/Main.lean) with `Median.Circuit.mainDet` and `Median.Circuit.mainRandom`. The failure probability and mean query count are limits over all uniform finite seed tapes. [Median/Bounds.lean](Median/Bounds.lean) contains `timeoutMCSP`. The machine calls explicit Boolean predicates, with no assumed counting or sampling oracle. Its formal cost is the number of answers. The quantified-circuit compiler, tape-level time and space bounds, and general circuit-synthesis lower-bound argument are proved on paper only. See the ledger for the exact boundary.

## Build

Install elan and Python 3.10 or later. The toolchain selects Lean 4.19.0. The manifest pins mathlib and its dependencies. Allow several GB for the initial dependency cache.

```sh
lake exe cache get
bash verify.sh
```

The script builds the project, runs the axiom report for 137 declarations and checks the manifest before running Python regression tests. To add new declarations, regenerate the report source with `python3 audit.py --generate`. To typeset the PDF use `python3 -m pip install typst==0.15.2` and `python3 build_paper.py`. PDF metadata and fonts can differ across systems.

The reference run is in [verification.txt](verification.txt). Results have not undergone independent peer review. The project is led by Dmitry Khanukov. Mathematical reconstruction, programming and drafting used AI assistance.
