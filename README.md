# Proper one-pass search-MCSP with a linear number of circuit selections

**Preprint 0.3.0** · [PDF](paper.pdf) · [Source](paper.typ) · [Verification ledger](AUDIT.md) · [Archival notes](ZENODO.md)

A bounded circuit matching the prefix can serve as both a predictor and a succinct record of all earlier bits. Ordering descriptions lexicographically by their truth tables lets us control the number of replacements. The randomized selector uses nested buckets of a single Toeplitz hash. The deterministic selector uses small-set covers and a powered gap test.

For L-bit descriptions, set B = 3L + 1. In the formal one-bit query model:

| Algorithm | Attempts or selections | Decision calls |
|---|---:|---:|
| Deterministic | ≤ B | ≤ (2L + 1)B + 1 |
| Las Vegas | mean ≤ 32B/3 | mean ≤ 1 + (2L + 3)32B/3 |

A cap of 32B attempts yields timeout probability at most 1/3. Every completed answer is exact. The list-input model also detects premature EOF and trailing input, including after early rejection. It establishes no complexity-class separation.

## Read the verified statements

* [Main.lean](Median/Main.lean) contains `mainDet` and `mainRandom`. The probability and expected query bounds are limits of uniform finite-tape averages. [Bounds.lean](Median/Bounds.lean) contains `timeoutMCSP`. [Input.lean](Median/Input.lean) proves that one-way reads preserve answers and query counts.
* [LowerBound.lean](Median/LowerBound.lean) proves Theorem 2 for n ≥ 226 and s = 2^⌈√n⌉. Every proper plan has a realizable input forcing at least L/192 changes. For a randomized plan a single fixed realizable input forces at least L/384 expected changes. The result counts changes of prefix-consistent commitments. It leaves open the number of oracle calls needed by other models.
* [Reduction.lean](Median/Reduction.lean) proves `exactBinary` and `exactWidth` for all five oracle requests. `toCircuit` additionally requires a clocked machine implementing the relevant matrix. [Compiler.lean](Median/Compiler.lean) hardwires the instance into the imported time-to-circuit compiler.
* [Imported sources](vendor/pnp2/README.md) come from [khanukov/p-np2](https://github.com/khanukov/p-np2/tree/88f8c84eb0026a2f991640a7cc45c337ee2251c0/pnp3/Complexity). The build uses only these thirteen modules, each checked against a pinned SHA-256 digest. The same DAG library also supplies gate sharing for the constructive synthesis proof.

**Verification boundary.** The verified search model counts one-bit answers to explicit predicates. The fixed Turing machines for the five matrices, serialization and uniform production of complete-language queries, and time and scratch on one work tape are paper arguments. The end-to-end machine complexity claim remains open in Lean. See the [ledger](AUDIT.md) for the exact dependencies.

## Build

Install elan and Python 3.10 or later. The toolchain selects Lean 4.19.0. The manifest pins mathlib and its dependencies. Allow several GB for the initial dependency cache.

```sh
lake exe cache get
bash verify.sh
```

The script builds the project, checks the imported snapshot, runs the axiom report for 199 local declarations and three imported compiler theorems, and checks the manifest before running Python regression tests. To add new declarations, regenerate the report source with `python3 audit.py --generate`. To typeset the PDF use `python3 -m pip install typst==0.15.2` and `python3 build_paper.py`. PDF metadata and fonts can differ across systems.

The reference run is in [verification.txt](verification.txt). Results have not undergone independent peer review. The project is led by Dmitry Khanukov. Mathematical reconstruction, programming and drafting used AI assistance.
