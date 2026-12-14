# Claim ledger and priority review

Review dated 14 December 2026. This is an internal reconstruction from MCSP-138, without external refereeing.

| Claim | Assumptions and dependency | Proof / Lean name | Coverage |
|---|---|---|---|
| Prefix replacement | agreement before error | §1, replacement | checked |
| Strict side and shrink | selection-time balance, retained sublist | §1, asymmetric, shrink | checked |
| Pivot exists | nonempty list, duplicates allowed | §1, firstDiff, transLE, pivot, existsBalanced | checked via sorting |
| Complete run exists | abstract table list | §1, total, start | checked, existential |
| Output and failure | Run rules | §1, exactSearch | checked |
| Selection budget | initial length at most 2^L | §1, peel, budget | checked |
| Level-three selector | explicit encoding, quantified circuit truth | §2 | paper only |
| Level-two selector | Toeplitz seed, conditional isolation | §3, isolationArithmetic | only 3q² ≤ 32G(q−m) checked for 2m ≤ q ≤ 4m and 2G ≥ m |
| Expected cost and cap | fresh coins, fixed input | §3 | paper only |
| Optimal order of changes | prefix consistency, s = 2^ceil(sqrt(n)) | §4, fairTree | only aggregate tree error identity checked |
| Machine implementation | one work tape, pausable input, one-bit oracle | §§1–3 | paper only |

Run stores a ghost list at phase boundaries. The list is never constructed by the succinct algorithm. A successful final phase costs one selection. Empty rejection costs zero. The abstract order may inspect infinite extensions, so choose zero extensions for finite circuit tables. The relation returns a table occurrence up to equality. Retaining its description and the computational implementation of selection require the paper argument. The randomized runs need not satisfy the deterministic balance premise.

## Closest comparison

Let B be of order s log s and consider s log s much smaller than N. All rows return exact witnesses on completion.

| Algorithm | Selection or merge schedule | Answer model | Ordinary time | Scratch / query length |
|---|---|---|---|---|
| McKay–Murray–Williams, Algorithm 1, Thm 4.1 | Θ(N/B) on YES | B-scale string function, PH output bits for ordinary circuits | O(N) with that oracle | O(B) / O(B) |
| Relaxed block reconstruction | same schedule | O(L) level-two bits per block by fixing | N poly(n,s) | polynomial / polynomial |
| §2 | O(L) | O(L²) level-three bits total | N poly(n,s) | polynomial / polynomial |
| §3 | expected O(L) attempts | expected O(L²) level-two bits total | expected N poly(n,s) | polynomial / polynomial |

The relaxed algorithm is our comparison, not an attributed result. checks.py reproduces its prefix and block semantics by enumeration. The synthetic comparison measures phase counts only. A merge can keep the old code. Counting scheduled merges is different from counting forced changes. Neither baseline proves a lower bound on optimal queries. If B approaches N, the fixed schedule can be preferable.

## Priority risks and failed variants

Searches covered streaming search-MCSP and oracle queries, fixed-order and transductive mistake bounds, lexicographic medians, witness isolation and approximate counting. The primary comparison was [MMW](https://people.csail.mit.edu/rrw/MCSP-MKTP-stoc19.pdf), particularly Algorithm 1 and Theorem 4.1. See the paper for the other references. This is a targeted search, without exhaustive citation or unpublished-work coverage.

* Proper prefix storage and direct witness output already occur in MMW. Recovering any feasible bounded code also takes only level two. The candidate contribution is the quantitative combination of sparse rebuilding and succinct selection.
* Exact medians may require counting beyond the asserted oracle. The implementation uses a gap predicate. Binary search maintains opposite endpoint answers only.
* With class 00,01,10 and pivot 01, target 00, the second bit is wrong. The selection class has three members but the pre-error class has two. Silent shrinkage must be included in the accounting.
* With 00 and 11 and target ?1, predicting 00 at the unknown bit can destroy feasibility. Partial tables and the optional majority constructions in the source note are outside these claims.
* The initial independent-hash proof used 49/2048. Nested buckets eliminate the loss for earlier levels. Never multiply probabilities of events at different depths of this same hash.
* The change lower bound uses standard synthesis and fresh bits. It is a model clarification, not a general streaming lower bound. Isolation, halving and synthesis are established techniques. No first-ever claim is warranted.

A short note or a section in a broader paper is defensible. Stronger standalone evidence would include a query tradeoff against adaptive block methods, or preserving the much tighter MMW space and query lengths. Independent review of uniformity and priority remains advisable.
