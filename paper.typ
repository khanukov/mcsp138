#set page(paper: "a4", margin: (x: 24mm, top: 24mm, bottom: 22mm),
  header: context if counter(page).get().first() > 1 [
    #set text(size: 8pt, fill: rgb("#405969"))
    MCSP-138 #h(1fr) Proper one-pass search-MCSP #line(length: 100%,stroke: .4pt + rgb("#bbcccf"))
  ], footer: context [#set text(size: 8.5pt,fill: rgb("#405969"))
    Preprint 0.4.1 · 14 December 2026 #h(1fr) #counter(page).display("1 / 1",both:true)])
#set text(size: 10.9pt, lang: "en")
#set par(justify: true, leading: .63em)
#set heading(numbering: "1.")
#show heading: set text(fill: rgb("#16465d"))
#show link: set text(fill: rgb("#106688"))
#let title = "Proper one-pass search-MCSP with a linear number of circuit selections"
#let author = "Dmitry Khanukov"
#set document(title:title, author:author, date:datetime(year:2026,month:12,day:14))
#align(center)[
  #text(size: 9pt,tracking: 1.4pt,fill: rgb("#106688"))[COMPUTATIONAL COMPLEXITY  /  PREPRINT]
  #v(7pt)
  #text(size: 20pt,weight:"bold")[Proper one-pass search-MCSP with a linear number of circuit selections]
  #v(5pt)
  #text(size: 12pt)[#author] \
  #text(size: 9.5pt)[14 December 2026 · Version 0.4.1 · #link("https://github.com/khanukov/mcsp138")[github.com/khanukov/mcsp138]] \
  #text(size: 9pt)[© 2026 #author · #link("https://creativecommons.org/licenses/by/4.0/")[CC BY 4.0]]
]
#v(6pt)
*Abstract.* Given a truth table in address order, search-MCSP asks for a bounded circuit that computes it, if one exists. We retain one genuine circuit throughout each prediction phase. Ordering codes by their truth tables makes every first error eliminate one side of a pivot. For descriptions of length $L$, this gives at most $3L+1$ deterministic selections with $O(L^2)$ level-three decision queries. A nested Toeplitz hash gives a Las Vegas algorithm using expected $O(L^2)$ level-two queries. We prove a matching order bound on changes for predictors committed to prefix consistency in a subexponential regime. Lean verifies the streaming algorithms, fixed binary queries, query tape, almost-sure termination, expected costs and change lower bound. The time and space analysis for a single work tape is given on paper.

= Setting and contribution

A circuit consistent with a prefix stores enough information to test future replacements. The choice of replacement determines how often a search is necessary. The block algorithm of McKay, Murray and Williams [1] schedules a merge every $Theta(s log s)$ bits. We choose a code whose first error certifies substantial progress, however long it takes to occur.

Let $n >= 1$, $s >= n$, $N=2^n$. Parameters are given in unary before a pausable one-way stream of exactly $N$ bits in increasing binary address order. The basis consists of binary AND and OR, unary NOT, free input wires and constants, unrestricted fanout and one output. We charge one gate per operation. A correct answer is any valid circuit of at most $s$ gates computing the stream, or NONE precisely when no such circuit exists.

*Encoding.* Put $w=floor(log_2(n+s+1))+1$ and $L=2w+s(2+2w)$. The first two big-endian fields give the gate count and output index. Each slot gives a two-bit operation followed by two $w$-bit indices. Wires 0 and 1 are constants. The following $n$ wires are input bits from low to high. Each used slot refers only to earlier wires. Codes 0, 1 and 2 designate AND, OR and NOT. The second operand of NOT and all unused slots are zero. This represents every allowed circuit after topological ordering. Distinct codes count separately, even with equal truth tables.

*Scale of the result.* At $s=2^ceil(sqrt(n))$, one has $L=Theta(s sqrt(n))$ and $N=2^n$. The number of decision queries in either bound is then $2^(O(sqrt(n)))$ despite the length of the stream. The input still requires a full scan. The reduction trades large polynomial overhead in the short parameters for a bound on how often the oracle is used.

#pagebreak()
= Main results

*Theorem 1 (selection and query bounds).* For the encoding above, the following one-pass search procedures are exact on completion. A selection installs a circuit. An attempt may instead retry without reading the stream. Each oracle answer is one bit. Let $B=3L+1$.

#table(columns:(1.25fr,1fr,1.65fr),inset:6pt,stroke:.35pt+rgb("#a8babf"),
  table.header([*Procedure*],[*Phase bound*],[*Total decision queries*]),
  [Deterministic, $Sigma_3^P$],[At most $B$],[At most $(2L+1)B+1$],
  [Las Vegas, $Sigma_2^P$],[Mean at most $frac(32B,3)$],[Mean at most $1+(2L+3)frac(32B,3)$])
Each randomized attempt uses $3L+1$ fresh fair bits. The probability of exhausting a budget of $32B$ attempts without a result is at most $1/3$. A timed-out search returns TIMEOUT. If decision mode treats TIMEOUT as rejection, only false negatives are possible. For each fixed input, the uncapped search terminates almost surely.

*Machine interpretation.* Use a fixed complete language at the stated level, with ordinary work $N "poly"(n,s)$, polynomial scratch and polynomial query length in $(n,s)$. Time is in expectation for Las Vegas. During a scan only the current circuit, address and finite control persist besides the parameters. The capped version retains a counter. Section 5 explains which steps of the machine interpretation are outside Lean.

== Why the order matters

For a prefix of length $a$, let $V$ consist of all valid descriptions agreeing with every bit read so far. Choose $C in V$ and predict with it until the first discrepancy at address $i$ with actual bit $b$. Then the new set is exactly
$ {D " valid" : (forall j < i, D(j)=C(j)) and D(i)=b}. $
Indeed $C$ agrees with the initial prefix and with every intervening bit. Testing replacement uses just $(C,i,b)$ and the parameters. An empty set certifies rejection. If scanning reaches the end, $C$ is an exact answer. An error on the last bit still requires replacement or rejection.

Order codes by the lexicographic order of their tables with arbitrary tie breaking. If $b=0$ all survivors are strictly below $C$, otherwise all are strictly above it. Ties cannot survive. Write $m=|V|$ at the time of selection. Each strict side of a median has size at most $m/2$. Call a code balanced when both sides have size at most $3m/4$. At most $m/4$ ranks fail at each end, hence at least half the codes are balanced. Each balanced error leaves at most $3m/4$ codes. Three such errors more than halve the selection-time mass. Other errors never increase it.

*Example.* Suppose the possible tables are 00, 01 and 10 and the chosen pivot is 01. On input 00, the first correct prediction silently removes 10. The second bit is an error and only 00 remains. The proof charges the reduction from three codes to one against the selection that installed 01. No record of the first bit has to be stored separately.

#pagebreak()
= Deterministic selection by isolation certificates

The selector needs one-sided certificates for small sets, even when membership itself requires two quantifier blocks. We spell out a version of the classical hashing method [3,4]. The polynomial factors are deliberately generous.

== The hashing family

All vectors are binary. On $d$-bit words use a $(d+1) times d$ Toeplitz matrix $T$ with independent fair diagonals, and add a uniform independent $(d+1)$-bit offset. Write $h_k$ for the first $k$ output bits, $0<=k<=d+1$. For $d>=1$ the seed consists of $2d$ diagonal bits and $d+1$ offset bits.

For nonzero $z$ let $j$ be its first nonzero column. Row $i$ of $T z$ contains diagonal $i+d-1-j$ with coefficient one. All other contributing diagonals have smaller indices. Assigning these pivot diagonals in order realizes any desired output. Thus on distinct inputs $x,y$ we can realize any pair of images by first prescribing $T(x-y)$ and then adjusting the offset. The map from seeds to image pairs is linear and onto. Translation bijects its fibers. Hence the images are independent uniform vectors, also after truncation, and the collision probability equals $2^(-k)$.

== A small-set certificate

For $A subset.eq {0,1}^d$, a cover consists of $d+1$ seeds such that every $x in A$ is isolated in $A$ by at least one of their $k$-bit hashes. Isolation means no other member has its image.

*Lemma 1.* If $2|A| <= 2^k$, a cover exists. Conversely every cover gives $|A| <= (d+1)2^k$.

*Proof.* For each $x$, one seed fails to isolate it with probability at most $(|A|-1)2^(-k) <= 1/2$. The empty set needs no check. With independent seeds the probability that some point is missed by every hash is at most $2^d 2^(-(d+1))<1$. Conversely map each point to an isolating index and its image. This map is injective. #h(1fr) $square$

== Amplifying the gap

For a set $S$ of $L$-bit codes and a positive threshold $M$, put $t=128(L+1)$, $d=t L$, and $A=S^t$, flattened by concatenation. Define $"Small"(S,M)$ to hold if $S$ is empty or if some $k<=d+1$ and cover satisfy
$ (d+1)2^k < M^t. $
This last comparison uses binary integers with polynomially many bits for the thresholds used below. The algorithm never computes $|S|$.

#pagebreak()
*Lemma 2.* The certificate holds if $16|S|<=15M$ and fails if $M<=|S|$.

*Proof.* The latter follows from Lemma 1 and $|A|=|S|^t$. For nonempty small $S$, choose the least $k$ with $2|A|<=2^k$. Then $k<=d+1$ and $2^k<=4|A|$. Now
$ 4(d+1) < 2^(8(L+1)), quad 2 dot 15^16 <= 16^16. $
The first follows at $L=0,1$ directly and then by induction since the right side grows by 256 and the left by at most 3 for $L>=1$. Raising the second inequality to $8(L+1)$ and applying the small-set assumption yields $4(d+1)|S|^t < M^t$. Lemma 1 supplies the cover. #h(1fr) $square$

== Quantifier accounting

Write membership as $exists a forall u R(x,a,u)$ with a polynomial-time matrix and polynomial-length variables. Prefix consistency requires only a universal address. For a strict side, also guess the first differing address, check the orientation there and universally check earlier equality. Use zero extension beyond the table. For tuples, guess all component witnesses and universally select a component and its challenge.

For fixed seeds, a failure of covering is witnessed by a tuple $x$, a tuple $Y_i$ colliding with it for each index $i$, and membership witnesses for all these tuples. A single universal challenge suffices to check their conjunction. Equivalently the cover requires
$ forall x,a,Y,b quad exists i,u : quad
  not R'(x,a,u) or not R'(Y_i,b_i,u) or x=Y_i or h_i(x) != h_i(Y_i), $
where $R'$ is the tuple matrix and $h_i$ denotes the hash for seed $i$ at the chosen length. Guessing the family first gives three blocks. Emptiness itself is $forall x,a exists u : not R(x,a,u)$. A leading branch bit lets it share the three-block format. All lists have polynomial length. The proof uses no exact counting subroutine.

== Threshold and witness recovery

On nonempty $V$ use a false endpoint 1 and a true sentinel $2^L+1$ for the small-set test, forcing true above the universe. Bisect $L$ times retaining opposite answers. For adjacent endpoints $U,U+1$, Lemma 2 gives
$ m<=U, quad 15U<16m. $
No monotonicity in the gap is required. Set $M=ceil(frac(2U,3))$. Require $C in V$ and small-set certificates for both strict sides at $M$. A median passes since $m/2<=frac(15M,16)$. Every passing side has integer size below $M$, hence below $frac(2U,3)<frac(3m,4)$. An existential code prefix extension test shares the leading block. Fixing $L$ bits by trying zero first gives a balanced code with $2L$ total queries after nonemptiness.

At the start the class has at most $2^L$ codes. After $3L+1$ balanced errors the remaining cardinality is at most $2^L(3/4)^(3L+1)<1$. If every selection ends in error, the next viability check must reject. The class can also empty earlier. If any selection reaches EOF it already gives the witness. Including one viability check per selection and at most one final check gives $(2L+1)B+1$.

#pagebreak()
= Randomized selection and stopping

== One seed for all bucket levels

Following the isolation approach [5,6], for nonempty $V$ draw one seed from Section 3 with $d=L$. Let $B_j$ be the codes whose first $j$ hash bits are zero. Use the same seed at every depth. These buckets are nested and $B_0=V$. By bisection with an empty sentinel at $L+2$, find the deepest nonempty bucket. One can stop after $ceil(log_2(L+2))$ steps. The formal algorithm uses $L+1$ padded steps, repeating an endpoint when adjacent. Check if two distinct codes remain. If so, retry. Otherwise recover the unique member by $L$ prefix tests.

Bucket nonemptiness, extension by a specified prefix, and existence of two distinct members each guess at most two codes, then universally check agreement. Hash checks are deterministic. This yields level-two queries. Including the initial viability check, the attempt costs at most $2L+3$ calls.

*Lemma 3.* A fresh attempt returns a balanced code with probability at least $3/32$, for every nonempty class.

*Proof.* For analysis choose $k$ with $2m <= q=2^k <= 4m$, $k<=L+1$. For each balanced code the probability of being alone in $B_k$ is at least $1/q-(m-1)/q^2$. Indeed subtract the union bound for joint hits from the marginal probability. These singleton events are disjoint. If any occurs, every nonempty deeper bucket has the very same member. Writing $x=m/q in [1/4,1/2]$ gives a total of at least $frac(x(1-x),2)>=3/32$. No independence between depths is assumed. #h(1fr) $square$

== Finite tapes and the limit

Put $F(m)=min {j>=0 : m 3^j < 4^j}$. It vanishes at zero and is nondecreasing. Since $2 dot 3^3<4^3$, $F(2^L)<=3L+1=B$. A balanced return lowers $F$ by at least one, counting both completed answers as mass zero. Other attempts cannot increase it. Conditioning on the current state, the expected potential drop is at least $3/32$ per executed attempt.

For fixed input, let $P$ be the attempt count. Over all length-$J$ tapes, sum the expected drops through the first $J$ positions, assigning zero cost after completion. Telescoping gives
$ 3 bb(E)[min(P,J)] <= 32 F(m), quad
   3J Pr[P>J] <= 32B. $
Thus survival tends to zero, and the increasing truncated means converge to a value at most $frac(32B,3)$. Under the product of uniform seed measures, every length-$J$ prefix has the same mass. Extending a completed tape preserves both its result and call count. Monotone convergence identifies the increasing call and attempt averages with their infinite-tape expectations. At $J=32B$ the timeout probability is at most $1/3$. A final viability test costs at most one extra call. This proves the query bounds of Theorem 1.

#pagebreak()
= Two fixed binary oracles

Use one pausable, one-way read-only input and one two-way work tape with a query region and a one-bit answer register. Only the oracle's decision is free. We specify two languages independent of $n$, $s$ and the stream.

== Syntax and semantics

A job consists of three lengths $a,b,c$ and a finite expression $e$. Its truth condition is
$ exists x in {0,1}^a forall y in {0,1}^b exists z in {0,1}^c : e(x,y,z) != 0. $
Write $A_3$ for the set of true jobs in canonical binary form. The language $A_2$ also requires $c=0$. There is exactly one empty last assignment. The deterministic algorithm uses $A_3$ throughout, including for the two-block jobs.

The expression has unsigned literals, single-bit reads from the three blocks or a local register list, binary operations, a conditional, and two instructions with a scoped continuation. One appends the truth bit of an expression to the registers, and the other starts the continuation with empty registers. The list starts empty. Missing bits read as zero. The binary operations are addition, multiplication, remainder (return the dividend for divisor zero), appending a bit, bit extraction, equality, two order comparisons, AND, OR and XOR. Boolean operations interpret nonzero as true. There are no subroutine parameters.

Lengths, constructor tags and operation tags use a run of ones terminated by zero. Literals and block identifiers use low-to-high pairs $(1,b_i)$ followed by zero, with no redundant high zeros. The expression is in prefix order. The decoder rejects leftover input and the language requires exact re-encoding. Structural induction gives `parse (write q) = some q` for every job $q$.

== Completeness

For a string of length $m$, parsing, recomputing its encoding and checking equality take polynomial time. Every recursive call consumes a tag before visiting its children. On canonical jobs the block lengths sum to at most $m$. Each subtree returns a word with bit length at most its encoded size. For multiplication the operand lengths add, and other operations need at most one additional bit beyond the larger argument. A register read returns one bit. The number of visited nodes and the longest register list are each at most $m$. Binary arithmetic, bounded indexing and a stack with at most $m$ frames therefore give polynomial-time evaluation. Compare an index with the available length before reading it. This avoids a loop of exponential length for a large bit index.

For hardness, translate an ordinary quantified Boolean formula by replacing a variable with its indexed block read and connectives with the corresponding operations. Negation compares with zero. Induction preserves the matrix on every assignment. For $v=a+b+c$ explicitly quantified variables and $h$ formula nodes the output has at most $v+3+(20+2v)h$ bits and can be written in polynomial time. The standard characterization [10] now gives $Sigma_2^P$- and $Sigma_3^P$-completeness, respectively.

#pagebreak()
== Compiling the five questions

The compiler emits expressions for validity, gate evaluation, prefix comparison and hash equality. To simulate a candidate, start a fresh register list, append the constants and the address bits, then append one value per gate slot. Read the selected output. This shares intermediate gate outputs even if a wire has many uses. The previous code, discrepancy, seed and prefix, when needed, become constants in the syntax. Universal addresses use $n+1$ bits reduced modulo $N+1$, including one extra position. Similarly, each bounded index is decoded by a surjection, which preserves truth under either quantifier.

Put $t=128(L+1)$ and $d=t L$. A cover job with $w'$ auxiliary witness bits per code uses the block lengths
$ A = 1+(d+2)+(d+1)(3d+1), $
$ D(w') = L+w'+(d+2)(d+t w'), quad R=2(n+1)+(d+1)+t. $
The first block chooses the branch, cut and seeds. The second supplies an emptiness challenge and all rows from Section 3. The reply supplies two addresses and indices into the seeds and tuple components. A strict side uses an $n$-bit first difference. For each threshold the generator evaluates $(d+1)2^i < M^t$ once per possible cut $i=0,…,d+1$ and emits the resulting truth bits guarded by a cut comparison. Reachable thresholds have $O(L+1)$ bits, so the powers use $O(t(L+1))$ bits.

#table(columns:(1.5fr,1fr,1.25fr,.6fr),inset:4pt,stroke:.35pt+rgb("#a8babf"),
  table.header([*Question*],[$exists x$],[$forall y$],[$exists z$]),
  [Feasible or hashed prefix],[$L$],[$n+1$],[$0$],
  [Collision],[$2L$],[$n+1$],[$0$],
  [Threshold],[$A$],[$D(0)$],[$R$],
  [Balanced prefix],[$L+2A$],[$n+1+2D(n)$],[$2R$])

== Resource accounting

For every reachable query Lean bounds the full encoded length by $Q="Size.total"(n,s) <= 157596124348763011 (n+s+2)^16$. The constant is deliberately loose. The proof charges each emitted subtree and propagates a monomial bound through sums and products. In the query region write each bit and move right, ask once, then move left and erase each bit. A word of length $m$ costs $3m+1$ such actions, including the call, and leaves the head at the start. For $K$ questions the bounds are $Q K$ bits and $(3Q+1)K$ actions. The trace is used only in the proof.

Each query is generated by polynomially bounded loops over slots, fields, cut lengths, hash rows and columns. Binary arithmetic and copying subtrees cost polynomial time. One tape can simulate each local operation by repeated scans of its polynomial-size scratch region while the input waits. A serial implementation reuses the same buffers after each query, and discards completed attempts. It needs no unbounded attempt counter. A correct prediction costs one circuit evaluation and an address increment. At a mismatch we also pay for selection, with polynomial expected cost since each attempt succeeds with probability at least $3/32$. The capped variant has worst-case polynomial work per update, including its last check. Draining the remaining suffix on rejection or timeout and testing EOF detects length errors. The total ordinary work is $N "poly"(n,s)$, in expectation for Las Vegas. The finite-control simulation and standard PH characterization are paper arguments.

#pagebreak()
= Optimality within a prediction model

*Theorem 2.* Let $n>=226$, $r=ceil(sqrt(n))$ and $s=2^r$. A predictor commits to a valid prefix-consistent code before each next bit of every realizable input. Count changes between consecutive commitments. For every deterministic predictor some realizable input forces at least $L/192$ changes. For every randomized predictor some fixed realizable input forces at least $L/384$ expected changes.

*Proof.* Put $a=floor(log_2(floor(r/2)))$, $b=r-3$, $u=2^a$ and $H=2^(a+b)$. We have $r>=16$, $2r<=n<=r^2$, $8<=u<=r/2$ and $r<4u$. Thus $H<N$ and $s r<=32H$. Since $n<=r^2<=s$, the field width is at most $r+2$, giving $L<=6s r<=192H$.

Every labeling of the first $H$ addresses is realizable. Split the low $a+b$ bits into groups of $a$ and $b$. Build all $2^u$ functions on the first group once, each with a multiplexer tree costing at most $5u$ gates including the constant leaves. A tree on the second group selects the desired precomputed output for each column, using at most $4 dot 2^b$ gates. The shared circuit fits because $10u<=2^u$ and
$ 2^u (5u) + 4 dot 2^b <= 2^(2u)/2 + s/2 <= s. $
Encoding each gate, wiring constants and zeroing unused slots gives a valid code with the specified first $H$ outputs.

*A single target for randomized predictors.*

At any history shorter than $H$, both continuations occur. The two child codes must disagree on the new bit. At least one differs from the parent, so a deterministic adversary forces $H$ changes. Summing over both branches at each node gives at least $H 2^(H-1)$ changes over the $2^H$ prefixes. The final change is counted because $H<N$.

Fix a random tape to obtain a deterministic plan. Assume almost-sure consistency and measurable change counts. The count through $H$ is bounded by $H$, so we may integrate the finite sum. Some single prefix has expected cost at least $H/2$. Extend it by the circuit construction independently of the tape. This bounds changes of committed codes only. #h(1fr) $square$

*Quantifiers.* The target in the randomized assertion is fixed before drawing the private tape. A procedure that stores a block without committing to a consistent circuit at each intervening position is outside this model. The proof does not charge retries that leave the committed circuit unchanged.

#pagebreak()
= Related work and scope

== Proper prediction

Littlestone's halving argument [2] controls mistakes by reducing the mass of the version space. Kakade and Kalai [9, Section 3, Theorem 2] give a proper randomized rule for realizable transductive prediction. They sample uniformly from distinct consistent labelings at each prediction and bound the expected number of mistakes by the logarithm of the number of initial labelings.

For a fixed realizable stream their argument also gives a useful baseline for switches. Retain a uniform labeling until it errs and resample uniformly from the surviving labelings on each error. Conditional on a correct prediction, a previously uniform choice is uniform on the survivors. After an error resampling restores this distribution. Induction gives the same per-round marginals. If $m_i$ is the number of consistent labelings after round $i$, the expected number of errors is
$ sum_(i=1)^N (1-m_i/m_(i-1)) <= ln(m_0/m_N) <= L ln 2. $
The same calculation works for uniform codes with multiplicities. The existence of an abstract proper rule with few expected switches is thus already implicit in earlier work. The difficulty here is implementing selection on succinct inputs. Nested isolation avoids exact uniform sampling, handles rejection and gives a bound in one-bit queries. The deterministic rule exploits the fixed address order.

== Search-MCSP

McKay, Murray and Williams [1, Algorithm 1 and Theorem 4.1] already retain a proper prefix circuit and return a witness directly. Write $b=Theta(s log s)$ for their block length. The following comparison concerns realizable inputs with $b=o(N)$. Each merge is a scheduled operation even if the circuit stays unchanged.

#table(columns:(1.3fr,.95fr,1.65fr),inset:5pt,stroke:.35pt+rgb("#a8babf"),
  table.header([*Method*],[*Schedule*],[*Oracle access*]),
  [Block merge [1]],[$Theta(N/b)$],[One string-valued merge per block],
  [Relaxed block merge],[Same],[$O(L)$ level-two bits per block],
  [Section 3],[$O(L)$],[$O(L^2)$ level-three bits total],
  [Section 4],[Mean $O(L)$],[Mean $O(L^2)$ level-two bits total])

The relaxed comparison guesses any bounded code, universally checks the old prefix and directly checks the stored block. Prefix fixing gives its decision cost. Thus the oracle level alone does not distinguish Section 4. The schedule advantage is asymptotic when $L b=o(N)$. The function-oracle implementation of [1] achieves linear ordinary time and $O(b)$ space and query length, and covers oracle circuits. Our bounds allow substantially larger queries and scratch. Theorem 2 is silent about the optimal number of oracle calls.

The full-prefix rule also depends on every bit being labeled. For codes 00 and 11 and partial table ?1, filling the unknown bit with zero loses the witness 11. Our work tape with a pausable input differs from the one-tape lower-bound setting of [7]. The change bound applies only to predictors that commit to a consistent circuit before each bit.

#pagebreak()
= Formal verification and reproducibility

The repository contains 54 local proof files and 13 imported Lean modules [8]. It uses Lean 4.19.0 with mathlib pinned by the Lake manifest. Run `lake exe cache get` and `bash verify.sh` in the repository root. The audit checks 383 local declarations and three imported compiler theorems. The only permitted foundational dependencies are `propext`, `Classical.choice` and `Quot.sound`. The test suite executes small serialized jobs and checks finite examples separately.

#table(columns:(1fr,1.65fr),stroke:.35pt+rgb("#a8babf"),inset:4pt,
  table.header([*Claim*],[*Selected Lean declarations*]),
  [Code and prefix restoration],[`bounded`, `rebuild`, `restore`, `scanRefines`],
  [Two-point independence],[`triangular`, `joint`, `fibers`, `pair`],
  [Small-set certificates],[`coverExists`, `coverBound`, `smallCert`, `largeNoCert`, `levelSpec`],
  [Selection and recovery],[`rebuildDSpec`, `rebuildRSpec`, `roundTrip`],
  [Finite estimates],[`centralMass`, `actualCost`, `actualTimeout`, `meanLimit`, `mainDet`, `mainRandom`],
  [Product probability space],[`mass`, `prefixAttempts`, `terminates`, `expectedAttempts`, `expectedCalls`, `deadline`],
  [Binary matrices and codec],[`exactWidth`, `checkerEv`, `direct`, `round`, `direct2`, `direct3`],
  [Boolean formula reduction],[`qbf2`, `qbf3`, `bytes`, `genericBudget`],
  [Size and operations],[`matrixBudget`, `envelope`, `detTraffic`, `randomTraffic`],
  [Query tape],[`faithful`, `cycles`, `detIO`, `randCycles`],
  [Whole input and fixed oracles],[`detStream`, `randStream`, `exact`, `malformed`, `zeroError`, `lasVegas`],
  [Circuit synthesis and changes],[`columnsCost`, `transfer`, `fullPrefix`, `detLower`, `fixedPrefix`, `randomLower`])

*Verification boundary.* The streaming functions accept a single binary decision function. Their semantic correctness uses the two specific languages in Section 5. Lean proves that an infinite independent seed stream almost surely gives a stable, correct result and that the supremum of truncated call counts equals its realized cost. Theorem 2 allows any probability space of proper plans with measurable costs.

The optional clocked circuit compiler [8] requires a machine implementing a matrix within a specified clock. The direct expressions avoid that premise. The identification of the fixed languages with the usual PH levels and the step-by-step time and space simulation of the entire algorithm on one work tape remain outside Lean. The code gives no efficient standalone solver for the two complete languages.

*Provenance.* The MCSP-138 project note proposed the prefix pivot and independent isolation trials. This reconstruction uses nested hashing, a small-set cover and a restricted change lower bound.

*Acknowledgments.* The author used Astra 6.3 for assistance with mathematical development, Lean formalization, drafting and checking. The preprint has not undergone independent peer review.

#pagebreak()
= References
+ D. M. McKay, C. D. Murray and R. R. Williams. #link("https://people.csail.mit.edu/rrw/MCSP-MKTP-stoc19.pdf")[Weak Lower Bounds on Resource-Bounded Compression Imply Strong Separations of Complexity Classes]. STOC, 2019. DOI 10.1145/3313276.3316396.
+ N. Littlestone. Learning Quickly When Irrelevant Attributes Abound: A New Linear-threshold Algorithm. Machine Learning 2, 285–318, 1988.
+ L. Stockmeyer. The Complexity of Approximate Counting. STOC, 1983.
+ M. Sipser. A complexity theoretic approach to randomness. STOC, 330–335, 1983.
+ L. G. Valiant and V. V. Vazirani. NP is as easy as detecting unique solutions. Theoretical Computer Science 47, 85–93, 1986.
+ M. R. Jerrum, L. G. Valiant and V. V. Vazirani. Random generation of combinatorial structures from a uniform distribution. Theoretical Computer Science 43, 169–188, 1986.
+ M. Cheraghchi, S. Hirahara, D. Myrisiotis and Y. Yoshida. #link("https://doi.org/10.4230/LIPIcs.STACS.2021.23")[One-Tape Turing Machine and Branching Program Lower Bounds for MCSP]. STACS, 2021.
+ #link("https://github.com/khanukov/p-np2/tree/88f8c84eb0026a2f991640a7cc45c337ee2251c0/pnp3/Complexity")[khanukov/p-np2, pnp3/Complexity]. DAG composition, multiplexer gadgets and the Uniform V1 clocked compiler. Source revision `88f8c84e`. Apache License 2.0. Exact file hashes accompany the imported sources.
+ S. Kakade and A. T. Kalai. #link("https://proceedings.neurips.cc/paper_files/paper/2005/file/17693c91d9204b7a7646284bb3adb603-Paper.pdf")[From Batch to Transductive Online Learning]. Advances in Neural Information Processing Systems 18, 2005. Section 3, Theorem 2.
+ C. Wrathall. #link("https://doi.org/10.1016/0304-3975(76)90062-1")[Complete sets and the polynomial-time hierarchy]. Theoretical Computer Science 3(1), 23–33, 1976.
