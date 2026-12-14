# Verification ledger · 0.3.0

The claims below refer to the December 2026 preprint and its pinned Lean sources. This ledger supersedes the 0.2.0 snapshot. A theorem qualified as checked is about the indicated definitions, with the stated scope.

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
| §5 Ordered raw input | Input.lean | readSpec, readBad, wrongLength, onlineRefines and streamSpec. Reading the head and passing only the suffix yields the exact answer and call count for all valid lengths. The outermost none denotes a length error. |
| §5 Binary quantifiers | Encoding.lean, Prenex.lean, Forms.lean, Reduction.lean | binary2, binary3, testSpec, exactBinary and exactWidth. Total surjections, the cover branch bit, both strict sides and all five request types have explicit binary blocks with exact lengths. |
| §5 Clocked circuit construction | Compiler.lean, Reduction.lean | deadline and polySize hold for any clocked UniformTM. compile2, compile3 and toCircuit transfer matrix correctness to quantified circuit truth under the explicit Implements2 or Implements3 premise. |
| §5 Uniform machine cost | Paper | Fixed matrix machines, encoding of instances, polynomial-time query writing, reductions to complete PH languages as string languages and one-work-tape time and space remain outside Lean. |
| §6 Circuit synthesis | Synthesis.lean, Packing.lean, Transfer.lean, Shatter.lean | columnsEval, columnsCost, pack, transfer and fullPrefix construct a valid code for every prefix of length H with H < 2^n and L ≤ 192H in the stated regime. |
| §6 Proper lower bound | LowerBound.lean | regime, newest, fork, average, opposite, fixedPrefix, detLower and randomLower. The exact floors, constants, valid inputs and expectation over a probability space of plans are checked. |

Files in the table other than Median.lean are under Median/. The legacy list-based development in Median.lean supplies the prefix and lexicographic lemmas and a separate abstract search proof. The new development uses finite sets of actual code vectors. The formalization is semantic, with classical choice for finite sets and truth predicates. It does not extract an efficient solver from Lean.

The deterministic cap is measured by a list of unit tokens. The randomized input consists of exactly the seed tapes used to define finite truncated averages. Unused suffixes are counted uniformly. The definition of almost-sure termination uses vanishing survival probabilities. No probability distribution on truth tables is assumed.

The inventory covers 199 local theorem and lemma declarations in 31 files and three upstream compiler theorems. It checks the transitive dependencies reported by Lean. The axiom inventory accepts propext, Classical.choice and Quot.sound only. No custom axioms or proof holes are allowed. Python tests are separate finite regression checks. This audit is internal, not a referee report.

## What the compiler proves

The [upstream source revision](vendor/pnp2/README.md) supplies acyclic circuits with shared gates, substitution, and a fixed finite-control machine with clock m^e + e. The compiler does not receive a decision proof as input. The hardwired instance occupies the first input positions. The rest are the quantified variables, in order. For total length m, `polySize` gives m^E + E + 2m with E fixed by the verifier and e. The extra term bounds substitution of the instance bits and input projections.

| Request | Original predicate | Binary blocks | Matrix equivalence |
|---|---|---|---|
| Feasibility | nonemptyQ | ∃∀ | existenceSpec |
| Hashed prefix | Q2prefix | ∃∀ | extensionSpec |
| Bucket collision | Q2pair | ∃∀ | twoSpec |
| Powered threshold | Q3size | ∃∀∃ | thresholdSpec |
| Balanced prefix | Q3prefix | ∃∀∃ | selectionSpec |

`exactWidth` counts the quantified variables. The instance itself is separate. A uniform complexity proof still needs one fixed verifier and exponent per tag, an encoding of reachable instances with parameter bounds, a proof of the corresponding `DecidesWithin` statements, and a timed algorithm for writing the output gates. Choosing a new machine for every instance would not establish that claim. No hypothesis of this kind enters `mainDet`, `mainRandom`, `streamSpec`, `exactBinary`, `detLower` or `randomLower`.

## Why the lower bound applies

The shared DAG computes every function of the low a bits once. The second multiplexer tree chooses one of these outputs using b further bits. `transfer` converts every in-budget DAG into the same parser and evaluator used by the upper bounds, including the constant-wire convention and padding. All H-bit labelings extend. There is a next prediction even after the H-th bit. The proof charges a change only between consecutive committed descriptions on a realizable history.

For the randomized claim, fixing the coins gives a plan. Properness holds almost surely. The proof assumes measurable finite-prefix costs and derives integrability from their deterministic bound. A finite sum over prefixes commutes with integration. The resulting target code is outside the expectation. These quantifiers exclude choosing a target after seeing private randomness.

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
