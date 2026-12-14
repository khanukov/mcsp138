#set page(paper: "a4", margin: (x: 24mm, top: 24mm, bottom: 22mm),
  header: context if counter(page).get().first() > 1 [
    #set text(size: 8pt, fill: rgb("#405969"))
    MCSP-138 #h(1fr) Proper one-pass search-MCSP #line(length: 100%,stroke: .4pt + rgb("#bbcccf"))
  ], footer: context [#set text(size: 8.5pt,fill: rgb("#405969"))
    Preprint 0.2.0 · 14 December 2026 #h(1fr) #counter(page).display("1 / 1",both:true)])
#set text(size: 10.9pt, lang: "en")
#set par(justify: true, leading: .63em)
#set heading(numbering: "1.")
#show heading: set text(fill: rgb("#16465d"))
#show link: set text(fill: rgb("#106688"))
#let title = "Proper one-pass search-MCSP with a linear number of circuit selections"
#set document(title:title)
#align(center)[
  #text(size: 9pt,tracking: 1.4pt,fill: rgb("#106688"))[COMPUTATIONAL COMPLEXITY  /  PREPRINT]
  #v(7pt)
  #text(size: 20pt,weight:"bold")[Proper one-pass search-MCSP with a linear number of circuit selections]
  #v(5pt)
  Research project led by Dmitry Khanukov \
  #text(size: 9.5pt)[14 December 2026 · Version 0.2.0 · #link("https://github.com/khanukov/mcsp138")[github.com/khanukov/mcsp138]]
]
#v(6pt)
*Abstract.* Given a truth table in address order, search-MCSP asks for a bounded circuit that computes it, if one exists. We retain one genuine circuit throughout each prediction phase. Ordering codes by their truth tables makes every first error eliminate one side of a pivot. For descriptions of length $L$, this gives at most $3L+1$ deterministic selections with $O(L^2)$ level-three decision queries. A nested Toeplitz hash gives a Las Vegas algorithm using expected $O(L^2)$ level-two queries. We prove a matching order bound on changes for predictors committed to prefix consistency in a subexponential regime. Lean verifies the finite algorithms, quantified predicates, query counts and probabilistic limits. We give the machine-cost analysis and circuit synthesis argument separately.

= Setting and contribution

A circuit consistent with a prefix stores enough information to test future replacements. The choice of replacement determines how often a search is necessary. The block algorithm of McKay, Murray and Williams [1] schedules a merge every $Theta(s log s)$ bits. We instead choose a code whose first error certifies substantial progress, however long it takes to occur.

Let $n >= 1$, $s >= n$, $N=2^n$. Parameters are given in unary before a pausable one-way stream of exactly $N$ bits in increasing binary address order. The basis consists of binary AND and OR, unary NOT, free input wires and constants, unrestricted fanout and one output. We charge one gate per operation. A correct answer is any valid circuit of at most $s$ gates computing the stream, or NONE precisely when no such circuit exists.

*Encoding.* Put $w=floor(log_2(n+s+1))+1$ and $L=2w+s(2+2w)$. The first two big-endian fields give the gate count and output index. Each slot gives a two-bit operation followed by two $w$-bit indices. Wires 0 and 1 are constants. The following $n$ wires are input bits from low to high. Each used slot refers only to earlier wires. Codes 0, 1 and 2 designate AND, OR and NOT. The second operand of NOT and all unused slots are zero. This represents every allowed circuit after topological ordering. Distinct codes count separately, even with equal truth tables.

#pagebreak()
= Main results

*Theorem 1 (selection and query bounds).* For the encoding above, the following one-pass search procedures are exact on completion. A selection installs a circuit. An attempt may instead retry without reading the stream. Each oracle answer is one bit. Let $B=3L+1$.

#table(columns:(1.25fr,1fr,1.65fr),inset:6pt,stroke:.35pt+rgb("#a8babf"),
  table.header([*Procedure*],[*Selections or attempts*],[*Total decision queries*]),
  [Deterministic, $Sigma_3^P$],[At most $B$],[$(2L+1)B+1$ at most],
  [Las Vegas, $Sigma_2^P$],[Mean at most $frac(32B,3)$],[Mean at most $1+(2L+3)frac(32B,3)$])
Each randomized attempt uses $3L+1$ fresh fair bits. The probability of exhausting a budget of $32B$ attempts without a result is at most $1/3$. A timed-out search returns TIMEOUT. If decision mode treats TIMEOUT as rejection, only false negatives are possible. For each fixed input, the uncapped search terminates almost surely.

*Machine interpretation.* Use a fixed complete language at the stated level, with ordinary work $N "poly"(n,s)$, polynomial scratch and polynomial query length in $(n,s)$. Time is in expectation for Las Vegas. During a scan only the current circuit, address and finite control persist besides the parameters. The capped version retains a counter. Section 5 explains which steps of the machine interpretation are outside Lean.

== Why the order matters

For a prefix of length $a$, let $V$ consist of all valid descriptions agreeing with every bit read so far. Choose $C in V$ and predict with it until the first discrepancy at address $i$ with actual bit $b$. Then the new set is exactly
$ {D " valid" : (forall j < i, D(j)=C(j)) and D(i)=b}. $
Indeed $C$ agrees with the initial prefix and with every intervening bit. Testing replacement uses just $(C,i,b)$ and the parameters. An empty set certifies rejection. If scanning reaches the end, $C$ is an exact answer. An error on the last bit still requires replacement or rejection.

Order codes by the lexicographic order of their tables with arbitrary tie breaking. If $b=0$ all survivors are strictly below $C$, otherwise all are strictly above it. Ties cannot survive. Write $m=|V|$ at the time of selection. Each strict side of a median has size at most $m/2$. Call a code balanced when both sides have size at most $3m/4$. At most $m/4$ ranks fail at each end, hence at least half the codes are balanced. Each balanced error leaves at most $3m/4$ codes. Three such errors more than halve the selection-time mass. Other errors never increase it.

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
where $R'$ is the tuple matrix and $h_i$ denotes the hash for seed $i$ at the chosen length. Guessing the family first gives three blocks. The empty case uses only two. All lists have polynomial length. The proof uses no exact counting subroutine.

== Threshold and witness recovery

On nonempty $V$ use a false endpoint 1 and a true sentinel $2^L+1$ for the small-set test, forcing true above the universe. Bisect $L$ times retaining opposite answers. For adjacent endpoints $U,U+1$, Lemma 2 gives
$ m<=U, quad 15U<16m. $
No monotonicity in the gap is required. Set $M=ceil(frac(2U,3))$. Require $C in V$ and small-set certificates for both strict sides at $M$. A median passes since $m/2<=frac(15M,16)$. Every passing side has integer size below $M$, hence below $frac(2U,3)<frac(3m,4)$. An existential code prefix extension test shares the leading block. Fixing $L$ bits by trying zero first gives a balanced code with $2L$ total queries after nonemptiness.

#pagebreak()
= Randomized selection and stopping

== One seed for all bucket levels

For a nonempty $V$ draw one seed from Section 3 with $d=L$. Let $B_j$ be the codes whose first $j$ hash bits are zero. Use the same seed at every depth. These buckets are nested and $B_0=V$. By bisection with an empty sentinel at $L+2$, find the deepest nonempty bucket. One can stop after $ceil(log_2(L+2))$ steps. The formal algorithm uses $L+1$ padded steps, repeating an endpoint when adjacent. Check if two distinct codes remain. If so, retry. Otherwise recover the unique member by $L$ prefix tests.

Bucket nonemptiness, extension by a specified prefix, and existence of two distinct members each guess at most two codes, then universally check agreement. Hash checks are deterministic. This yields level-two queries. Including the initial viability check, the attempt costs at most $2L+3$ calls.

*Lemma 3.* A fresh attempt returns a balanced code with probability at least $3/32$, for every nonempty class.

*Proof.* For analysis choose $k$ with $2m <= q=2^k <= 4m$, $k<=L+1$. For each balanced code the probability of being alone in $B_k$ is at least $1/q-(m-1)/q^2$. Indeed subtract the union bound for joint hits from the marginal probability. These singleton events are disjoint. If any occurs, every nonempty deeper bucket has the very same member. Writing $x=m/q in [1/4,1/2]$ gives a total of at least $frac(x(1-x),2)>=3/32$. No independence between depths is assumed. #h(1fr) $square$

== Finite tapes and the limit

Put $F(m)=min {j>=0 : m 3^j < 4^j}$. It vanishes at zero and is nondecreasing. Since $2 dot 3^3<4^3$, $F(2^L)<=3L+1=B$. A balanced return lowers $F$ by at least one, counting both completed answers as mass zero. Other attempts cannot increase it. Conditioning on the current state, the expected potential drop is at least $3/32$ per executed attempt.

For fixed input, let $P$ be the attempt count. Over all length-$J$ tapes, sum the expected drops through the first $J$ positions, assigning zero cost after completion. Telescoping gives
$ 3 bb(E)[min(P,J)] <= 32 F(m), quad
   3J Pr[P>J] <= 32B. $
Thus survival tends to zero, and the increasing truncated means converge to a value at most $frac(32B,3)$. Equivalently this is the expectation by monotone convergence. At $J=32B$ the timeout probability is at most $1/3$. A final viability test costs at most one extra call. This proves the query bounds of Theorem 1.

#pagebreak()
= The machine model and its limits

Use a one-way read-only input, a two-way work tape with a designated query region, and a one-bit answer register. The stream can pause while the oracle program runs. Query writing, arithmetic, candidate evaluation and reduction to the complete language count as ordinary work. Only the answer computation is free.

A fixed tagged query specifies the parameters, optional previous circuit, discrepancy address and label, together with the relevant threshold, prefix or seed. Level two uses the nonemptiness, bucket and collision tests. Level three additionally uses the count and selection predicates of Section 3. A universal prefix check ranges over $0$ through $N$ with an extra unused address, encodable in $n+1$ bits. Invalid binary encodings of universally quantified indices are ignored and existential indices must be valid.

In the deterministic certificate $d=128L(L+1)$, each of $d+1$ seeds has $3d+1$ bits. A tuple has $d$ bits, and each component witness for a strict side takes at most $n+1$ bits. A list of $d+1$ tuples with their witnesses therefore uses at most $(d+1)(d+t(n+1))$ bits. The comparison integers have $O(t(L+1))$ bits. The verifier consists of bounded loops over these fields, circuit evaluations at individual addresses, binary arithmetic and binary matrix products. Each operation takes polynomial time and space in $n,s$. Exponentially many addresses are handled by quantification.

A uniform reduction to quantified circuit truth unrolls the deterministic matrix verifier for a polynomial step bound, hardwiring the instance and exposing the quantified strings as input wires. Padding unused quantifier blocks and combining equal blocks preserves the level. This gives fixed complete languages with polynomial-length queries. On one tape, even repeated full scans of each polynomial-size local computation still cost polynomial time. There is no simulation that squares the full stream length.

During ordinary prediction evaluate one circuit per bit. Deterministic updates have polynomial worst-case cost. Fresh attempts give a geometric bound on conditional expected update time for the randomized algorithm, without a worst-case bound. This yields the stated ordinary running time and scratch bounds. The promise of exact length can be checked by draining the input on early rejection and inspecting one extra bit at EOF. Malformed input is separate from logical rejection.

*Scope of mechanization.* The Lean machine counts one bit per call to explicit quantified predicates. Its scan refinement reads successive addresses. The tape simulation, bit serialization, uniform reduction to a standard complete language and asymptotic costs in this section are mathematical arguments. A Lean theorem about one-bit predicate calls alone would not justify those costs.

#pagebreak()
= Optimality within a prediction model
*Theorem 2.* Let $r=ceil(sqrt(n))$ and $s=2^r$. Require a predictor to commit to a valid prefix-consistent circuit before every next bit and to restore consistency after each error. Count changes of circuit, including proactive changes. On some realizable input every deterministic strategy makes $Omega(L)$ changes. For every randomized strategy satisfying the rule, some fixed realizable input requires $Omega(L)$ expected changes.

*Proof.* For sufficiently large $r$ choose $q=floor(log_2(c s r))$ for a small fixed positive $c$. Put $H=2^q=Theta(s r)$, so $q<=n$ and $H<N$. Every labeling of the first $H$ addresses extends by repetition to an $n$-variable function depending only on the low $q$ bits. We give the elementary synthesis bound behind this step.

Split the $q$ variables into $a= floor(log_2(q/2))$ low variables and $q-a$ high variables. Generate all minterms of each group by successive conjunctions of literals, sharing prefixes. The cost is $O(2^a+2^(q-a)+q)$. Generate all functions of the low group as subset disjunctions of its minterms, removing one element of each nonempty subset to get its predecessor. This costs at most $2^(2^a)$ gates. For each high minterm conjoin it with the required low function and OR the results. The total is $O(2^q/q)$ since $q/4 < 2^a <= q/2$. As $q/r$ tends to one, choosing $c$ sufficiently small makes this at most $s$. The argument is a standard Shannon-Lupanov type construction.

Choose the first $H$ labels uniformly and independently, then repeat. Even given all past labels and the predictor's private coins, each next fresh bit is fair. Each error forces a change before the following prediction. The expected number is at least $H/2$, so some fixed table attains this expectation over private coins. For deterministic strategies one may also choose each fresh label opposite to the prediction. Since $L=Theta(s r)$, the claim follows. This argument does not bound oracle calls, and does not cover algorithms that defer predictions or allow inconsistent hypotheses.

= Related work and scope
McKay, Murray and Williams [1, Algorithm 1 and Theorem 4.1] already retain a proper prefix circuit. With block length $Theta(s log s)$ their procedure merges each next block with that circuit. On realizable inputs this schedule uses $Theta(N/(s log s))$ merges in our regime. A relaxed merge guesses any consistent bounded code, universally checks old addresses and directly checks the stored block. Thus level two alone is insufficient as a novelty claim. Our improvement concerns the number of selections relative to that schedule. Their function-oracle formulation gives linear time, shorter queries, less scratch and broader circuit coverage. We prove no separation against all merge algorithms.

Halving [2] controls errors by version-space mass. Here the ordered stream makes a single proper pivot usable through a whole run of correct predictions. The proof fails for arbitrary missing labels. With codes 00 and 11, filling the first unknown in the partial table ?1 with zero loses the witness 11. Our tape model also differs from the one-tape lower-bound setting of [7]. No separation of complexity classes follows.

#pagebreak()
= Formal verification and reproducibility

The source tree contains 20 proof files and an axiom manifest. It uses Lean 4.19.0 with mathlib pinned by the Lake manifest. Run `bash verify.sh` in the repository root. The script builds the project, checks the axiom report and runs finite regression tests. The 137 audited declarations depend only on standard Lean foundations. The project uses classical choice to describe finite quantified predicates and ghost sets. The companion proofs establish the corresponding decision-query programs.

#table(columns:(1fr,1.7fr),stroke:.35pt+rgb("#a8babf"),inset:5pt,
  table.header([*Claim*],[*Selected Lean declarations*]),
  [Code validity and prefix restoration],[`bounded`, `rebuild`, `restore`, `scanRefines`],
  [Two-point independence],[`triangular`, `joint`, `fibers`, `pair`],
  [Small-set certificates],[`coverExists`, `coverBound`, `smallCert`, `largeNoCert`, `levelSpec`],
  [Selectors and true code recovery],[`rebuildDSpec`, `rebuildRSpec`, `roundTrip`],
  [Search correctness],[`simulate`, `detCorrect`, `randCorrect`],
  [Finite probability and limits],[`centralMass`, `actualCost`, `actualTimeout`, `diesOut`, `meanLimit`],
  [Calls and timeout],[`mainDet`, `mainRandom`, `timeoutMCSP`],
  [Lower bound, tree identity only],[`fairTree`])
The mean query bound and vanishing timeout probability are limits over uniform finite tapes. The code-level task is defined by the stated parser and evaluator. The general synthesis argument of Theorem 2, the correspondence with arbitrary external circuit encodings, malformed inputs and the machine interpretation in Section 5 have not been formalized. No theorem here resolves P versus NP.

*Provenance.* The original MCSP-138 research note suggested a proper prefix pivot and independent isolation trials. The reconstruction uses nested hashing, a small-set cover and a restricted lower bound. AI assistance was used in mathematical development, implementation, drafting and checking. This preprint has not undergone external peer review.

#pagebreak()
= References
+ D. M. McKay, C. D. Murray and R. R. Williams. #link("https://people.csail.mit.edu/rrw/MCSP-MKTP-stoc19.pdf")[Weak Lower Bounds on Resource-Bounded Compression Imply Strong Separations of Complexity Classes]. STOC, 2019. DOI 10.1145/3313276.3316396.
+ N. Littlestone. Learning Quickly When Irrelevant Attributes Abound: A New Linear-threshold Algorithm. Machine Learning 2, 285–318, 1988.
+ L. Stockmeyer. The Complexity of Approximate Counting. STOC, 1983.
+ M. Sipser. A complexity theoretic approach to randomness. STOC, 330–335, 1983.
+ L. G. Valiant and V. V. Vazirani. NP is as easy as detecting unique solutions. Theoretical Computer Science 47, 85–93, 1986.
+ M. R. Jerrum, L. G. Valiant and V. V. Vazirani. Random generation of combinatorial structures from a uniform distribution. Theoretical Computer Science 43, 169–188, 1986.
+ M. Cheraghchi, S. Hirahara, D. Myrisiotis and Y. Yoshida. #link("https://doi.org/10.4230/LIPIcs.STACS.2021.23")[One-Tape Turing Machine and Branching Program Lower Bounds for MCSP]. STACS, 2021.
