# Verification ledger · 0.2.0

The claims below refer to the December 2026 preprint and its pinned Lean sources. The 0.1.0 ledger has been superseded. A theorem qualified as checked is about the indicated definitions, with the stated scope.

| Preprint claim | Lean source | Checked result |
|---|---|---|
| §1 Code-level search | Circuit.lean | read, slot, count, valid, table and correct define the precise language. bounded checks count and output. Valid descriptions form the initial space. |
| §2 Replacement | Circuit.lean, Scan.lean | rebuild, restore, scanRefines and progress. The next search starts strictly after the mismatch. |
| §2 Balanced fraction | Balance.lean | halfCenter handles duplicate tables by working with distinct vector codes. reduction proves the selection-time potential drop. |
| §3 Pairwise hash law | Hash.lean, Cover.lean | triangular, joint, fibers, bits, marginal, pair and collision count all seeds, including rectangular matrices. |
| §3 Gap lemma | Cover.lean, Gap.lean | coverExists, coverBound, amplify, tupleCount, smallCert and largeNoCert. The empty case is a separate disjunct. |
| §3 Quantified predicates | Quantifiers.lean | normalCover and levelSpec convert the cover test to explicit quantifiers over finite witnesses and challenges. |
| §3 Median selection | Search.lean | medianCode, adjacent, estimate, passingCentral, recoverExact (Oracle.lean), deterministic. Bisection maintains opposite answers without a monotonicity assumption. |
| §4 Isolation | Isolation.lean, Balance.lean | mass, inherits, probability, centralMass. The 3/32 guarantee is for the deepest nonempty bucket with one seed. |
| §4 Cost and stopping | Stopping.lean, Limits.lean, Tapes.lean | drift, expected, actualCost, actualTimeout, meanLimit and diesOut. Uniform tape sums are linked to the transition recurrence. |
| §§2–4 Query implementation | Selectors.lean, Queries.lean | candidateSpec, prefixSpec, pairSpec, depthSpec, sizeSpec, selectSpec, rebuildDSpec and rebuildRSpec. Counts include padded binary searches. |
| §§2–4 Operational search | Stream.lean, Machine.lean | driveSound, deterministicEnds, roundTrip and simulate. Output is a code. Outer none is timeout, some none is logical rejection. |
| §§2–4 Final results | Bounds.lean, Main.lean | mainDet, mainRandom, timeoutMCSP. Exactness, survival limit and expected query count concern the compact machine itself. |
| §5 Tape implementation | Paper | Uniform polynomial matrix evaluation, serialization and compilation into complete PH languages, one-tape simulation, asymptotic time, scratch and length validation remain outside Lean. |
| §6 Restricted lower bound | Median.lean | fairTree proves the full binary decision-tree mistake sum. The synthesis bound and its application to circuit classes remain on paper. |

Files in the table other than Median.lean are under Median/. The legacy list-based development in Median.lean supplies the prefix and lexicographic lemmas and a separate abstract search proof. The new development uses finite sets of actual code vectors. The formalization is semantic, with classical choice for finite sets and truth predicates. It does not extract an efficient solver from Lean.

The deterministic cap is measured by a list of unit tokens. The randomized input consists of exactly the seed tapes used to define finite truncated averages. Unused suffixes are counted uniformly. The definition of almost-sure termination uses vanishing survival probabilities. No probability distribution on truth tables is assumed.

The axiom inventory accepts propext, Classical.choice and Quot.sound only. No custom axioms or proof holes are allowed. Python tests are separate finite regression checks. This audit is internal, not a referee report.

## Closest comparison

Let B be of order s log s and consider s log s much smaller than N. All rows return exact witnesses on completion.

| Algorithm | Selection or merge schedule | Answer model | Ordinary time | Scratch / query length |
|---|---|---|---|---|
| McKay–Murray–Williams, Algorithm 1, Thm 4.1 | Θ(N/B) on YES | B-scale string function, PH output bits for ordinary circuits | O(N) with that oracle | O(B) / O(B) |
| Relaxed block reconstruction | same schedule | O(L) level-two bits per block by fixing | N poly(n,s) | polynomial / polynomial |
| §3 | O(L) | O(L²) level-three bits total | N poly(n,s) | polynomial / polynomial |
| §4 | expected O(L) attempts | expected O(L²) level-two bits total | expected N poly(n,s) | polynomial / polynomial |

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
