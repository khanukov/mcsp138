# Proper one-pass search-MCSP with a linear number of circuit selections

**Dmitry Khanukov** · [Citation](CITATION.cff) · [Licenses](LICENSE.md)

**Preprint 0.4.1** · [Paper](paper.pdf) · [Typst source](paper.typ) · [Verification ledger](AUDIT.md) · [Archival notes](ZENODO.md) · [Checks](https://github.com/khanukov/mcsp138/actions)

Given a truth table in address order and a gate budget, find a circuit within the budget or certify that none exists. A single prefix-consistent circuit represents the history. At its first mistake, every surviving description lies on the same strict side of its truth table in lexicographic order. This observation lets a balanced pivot serve for an entire run of correct predictions.

For codes of length L, put B = 3L + 1. Each algorithm uses one fixed binary decision language.

| Procedure | Selections or attempts | Queries over the entire stream |
|---|---:|---:|
| Deterministic, three blocks | ≤ B selections | ≤ (2L + 1)B + 1 |
| Las Vegas, two blocks | mean ≤ 32B/3 attempts | mean ≤ 1 + (2L + 3)32B/3 |

Each attempt consumes 3L + 1 fresh fair bits. The probability of TIMEOUT at 32B attempts is at most 1/3. A completed answer is exact. Malformed length, certified rejection and timeout are separate results.

In the regime n ≥ 226 and s = 2^⌈√n⌉ every proper predictor has a realizable input forcing at least L/192 changes. For a randomized predictor there is a single fixed realizable input forcing at least L/384 expected changes. This lower bound concerns changes of prefix-consistent commitments. It gives no lower bound on oracle calls in general.

## Read the Lean proofs

1. [Guarantees.lean](Median/Guarantees.lean) combines raw list input, binary queries and a one-bit channel. Start with `exact`, `zeroError`, `malformed`, `capped` and `lasVegas`.
2. [Infinite.lean](Median/Infinite.lean) proves `terminates`, `expectedAttempts`, `expectedCalls` and `deadline` under the infinite product of uniform seeds. [IID.lean](Median/IID.lean) connects finite averages to integrals. The result and actual number of calls stabilize almost surely.
3. [Executable.lean](Median/Executable.lean) runs both procedures with a single parameter of type `List Bool → Bool` for the oracle. [Fixed.lean](Median/Fixed.lean) compiles all five request types. [Wire.lean](Median/Wire.lean) defines the two languages, canonical serialization, parsing and decision equivalences. [Boolean.lean](Median/Boolean.lean) reduces two- and three-block quantified Boolean formulas.
4. [Growth.lean](Median/Growth.lean) gives a deliberately loose common upper bound of 157596124348763011(n+s+2)¹⁶ bits per reachable query. [Resources.lean](Median/Resources.lean) bounds intermediate words, register count and expression visits. [Traffic.lean](Median/Traffic.lean) bounds total query bits. [TapeIO.lean](Median/TapeIO.lean) verifies writing, answering and clearing a length-m query in 3m+1 channel actions.
5. [LowerBound.lean](Median/LowerBound.lean) proves the change bounds using the same circuit encoding. [Thirteen imported modules](vendor/pnp2/README.md) from [khanukov/p-np2](https://github.com/khanukov/p-np2/tree/88f8c84eb0026a2f991640a7cc45c337ee2251c0/pnp3/Complexity) supply shared-gate DAGs and a separate clocked compiler. Their Apache 2.0 license and checksums accompany the snapshot.

**Verification boundary.** Lean checks the mathematical and operational claims in the ledger. The standard characterization of PH and the overall ordinary running time and scratch on a single work tape are proved in the manuscript using standard machine arguments. In particular the channel cost excludes constructing the expression and fetching each bit for transmission. The direct query path has no hypothetical machine-implementation premise. The optional circuit route in [Reduction.lean](Median/Reduction.lean) has an explicit such premise.

## Reproduce

Use elan, Python 3.10 or later and a Unix shell with sha256sum. The toolchain selects Lean 4.19.0. The manifest pins mathlib and transitive dependencies. Allow several GB for the initial cache.

```sh
lake exe cache get
bash verify.sh
```

The script checks the imported snapshot, builds the Lean project, checks transitive axiom reports for 383 local declarations in 54 proof files and three imported compiler theorems, executes [small binary jobs](Smoke.lean) and runs [finite regression tests](checks.py). For new declarations regenerate the report source with `python3 audit.py --generate`. See [verification.txt](verification.txt) for the reference run. The only allowed foundational dependencies are `propext`, `Classical.choice` and `Quot.sound`.

To rebuild the preprint, run `python3 -m pip install typst==0.15.2` and `python3 build_paper.py`. The document date is fixed. Different fonts may change rendering.

## Citation and licenses

Dmitry Khanukov (2026). *Proper one-pass search-MCSP with a linear number of circuit selections*. Preprint, version 0.4.1. [PDF](paper.pdf) · [Citation metadata](CITATION.cff).

The [preprint and its Typst source](LICENSES/CC-BY-4.0.txt) are licensed under CC BY 4.0. The [original code](LICENSES/MIT.txt) is licensed under MIT. The [imported p-np2 sources](vendor/pnp2/LICENSE) retain Apache 2.0. See [license scope](LICENSE.md).

## Acknowledgments

The author used Astra 6.3 for assistance with mathematical development, Lean formalization, drafting and checking. The work has not undergone independent peer review.
