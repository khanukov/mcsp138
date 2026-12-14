#set page(paper: "a4", margin: (x: 24mm, y: 22mm), numbering: "1")
#set text(size: 10.7pt, lang: "en")
#set par(justify: true, leading: .62em)
#set heading(numbering: "1.")
#show heading: set text(fill: rgb("#16465d"))
#align(center)[
  #text(size: 19pt, weight: "bold")[Proper one-pass search-MCSP with a linear number of circuit selections]
  #v(6pt)
  Research draft · MCSP-138 · 14 December 2026 \
  Project lead: Dmitry Khanukov · Authorship pending review
]
#v(8pt)
*Abstract.* A circuit that agrees with the stream so far represents the entire prefix. We choose this circuit to control how often it must be replaced. In truth-table order, the first error eliminates one side of a pivot. Approximate counting gives a deterministic selector, while a nested hash gives a zero-error randomized selector one level lower in the polynomial hierarchy. For a standard subexponential threshold the number of selections is optimal up to constants among predictors required to maintain prefix consistency. The abstract deterministic core and two numerical lemmas are machine checked.

= Model and result
Let $n >= 1$, $s >= n$, $N=2^n$. The parameters are given in unary before a pausable, one-way stream of $N$ bits in increasing binary address order. Use AND and OR of fan-in two, unary NOT, free constants and input wires, unrestricted fanout and one output. Encode the gate count and $s$ topologically ordered slots with two type bits and two indices of width $ceil(log_2(n+s+2))$, plus an output index. Use zero for unused fields and reject invalid references. Thus $L=Theta(s log_2(n+s))$ bits suffice. We count descriptions, including distinct codes with identical tables. A correct answer is any valid code with at most $s$ gates computing the stream, or NONE if there is no such code.

*Theorem 1.* A deterministic algorithm makes at most $3L+1$ successful selections and $O(L^2)$ one-bit queries to a fixed $Sigma_3^P$-complete language. A Las Vegas algorithm uses a fixed $Sigma_2^P$-complete language, with expected at most $frac(32(3L+1),3)$ attempts and expected $O(L^2)$ queries. Each attempt uses $3L+1$ unbiased bits. Both use polynomial query length and scratch in $(n,s)$, and $N "poly"(n,s)$ ordinary time (expected for Las Vegas). Between selections the persistent scanning state consists of a code, an address including EOF, and constant control, besides the parameters. A capped variant adds a counter.

*Proof, part I.* At selection time let $V$ be all codes matching the prefix, $m=|V|$. Start with all valid codes. If empty, reject. Otherwise choose $C in V$. Scan until EOF or the first discrepancy at address $a$ with actual bit $b$. At EOF return $C$. At a discrepancy rebuild using precisely
$ {D " valid" : (forall x < a, D(x)=C(x)) and D(a)=b}. $
This equals the new prefix class by induction, even after arbitrarily many correct predictions. It can be defined from scratch without storing earlier classes. Thus rejection is sound, every realizable input retains its witnesses and a returned circuit is exact. The last bit may itself trigger a selection.

Order codes lexicographically by their tables, breaking ties by description. Every survivor lies strictly below $C$ if $b=0$, strictly above otherwise. Tied tables disappear. A median leaves at most $m/2$ survivors. Call a code balanced if each strict table side has size at most $frac(3m,4)$. At least half are balanced since fewer than or equal to $m/4$ ranks can fail at either end. Three balanced errors reduce mass by a factor at most $27/64 < 1/2$. Other errors never increase it. Starting at most $2^L$, there are at most $3L+1$ balanced selections including a possible final selection. The reference mass is measured when the pivot was chosen.

#pagebreak()
= Deterministic selection
We give the quantifier accounting because a counting oracle would change the result. The construction uses the approximate-counting and shift techniques of [3,4]. Membership in the current class is coNP. A strict table comparison has a $Sigma_2^P$ description: guess a differing address with prescribed orientation and universally check all earlier addresses. Consequently membership in either strict side intersected with the class, and in the class itself, has this same form.

*Gap lemma.* For any such set $A$ of $L$-bit codes there is a uniform $Pi_3^P$ test $G(A,M)$ accepting if $|A| >= M$ and rejecting if $|A| <= frac(15M,16)$. Inside the gap its answer is unconstrained. Take positive integer thresholds. Above $2^L$ reject, and at one use nonemptiness with a dummy leading universal block.

For $2 <= M <= 2^L$ put $k=floor(log_2(M^80/8))$, computed by integer bit length. Hash ordered 80-tuples, repetitions allowed, by a uniform binary affine map to $k$ bits. Distinct inputs have independent uniform images because each row gives two independent linear forms in the row and offset bits. Let $X$ count tuples in $A^80$ hitting zero. Its mean is $mu=|A|^80/2^k$ and variance at most $mu$. If large, $mu >= 8$ and Cauchy-Schwarz gives
$ Pr[X>0] >= mu^2/(mu^2+mu) >= 8/9. $
If small, the probability is at most $mu < 16(15/16)^80 < 1/8$.

Write $u=k(80L+1)$ for the random bits and take $R=64(u+1)^2$ independent trials. A challenge of length $d=u R$ succeeds if strictly more than half succeed. The probability of an erroneous majority is at most $2^R (1/8)^(R/2)=2^(-R/2)$ by a union bound over subsets. This is at most $1/(2(d+1))$ since $2^(R/2) >= (R/2)^2 >= 2(d+1)$ for $u>=1$. Success is still $Sigma_2^P$: guess a sufficient set of trials, their tuples and existential witnesses, then check all universal conditions together.

Let $S$ be the successful challenges. Require that for *every* list of $d+1$ shifts there exists a string whose XOR with each shift lies in $S$. In the dense case the shifted complements cover at most half the cube. In the sparse case independent uniform shifts leave expected intersection size at most $2^d (1/4)^(d+1)<1$, so some list fails. The common string and all success witnesses share one existential block. This proves the lemma with three blocks of polynomial size.

*Selecting a code.* After a nonemptiness check, bisect between accepted 1 and rejected $2^L+1$, preserving just those endpoint answers. At adjacency the accepted endpoint $U$ satisfies $m <= U < frac(16m,15)$. No monotonicity within the gap was used. Take $M=ceil(frac(2U,3))$. Require membership and rejection of both strict-side tests. A median passes since $m/2 <= frac(15M,16)$. Each passing side has integer size below $M$, hence strictly below $frac(2U,3) < frac(3m,4)$.

Both rejections are $Sigma_3^P$. Guessing a passing code with any prescribed code prefix preserves that level. Fix bits from left to right by asking whether extension by zero is feasible, otherwise append one. This costs $L$ calls plus $O(L)$ threshold calls, complementing answers when needed. This finishes the deterministic selection proof.

#pagebreak()
= A nested isolation algorithm
Only a constant chance of returning a balanced pivot is needed. We adapt pairwise isolation [5] and avoid the stronger goal of near-uniform generation [6].

Take $K=L+1$. Draw a $K times L$ binary Toeplitz matrix $T$ with independent fair diagonals and an independent uniform $K$-bit offset $b$. The cost is $K+L-1+K=3L+1$ random bits. Put $h(x)=T x+b$ over the binary field. For any nonzero difference $z$ choose its first nonzero column $j$. In row $i$ the diagonal indexed by $i-j$ appears with coefficient one and all other contributing diagonals have smaller indices. Revealing diagonals in increasing order gives a fresh fair bit per row of $T z$. Thus $T z$ is uniform. The offset makes $h(x)$ uniform independently of $T z$, proving pairwise independence for distinct codes, also after truncation.

Let $B_k$ be the codes in $V$ with at least $k$ leading hash zeros. After ruling out an empty class, binary search for the greatest $k in [0,K]$ with nonempty bucket, using a fictitious empty endpoint $K+1$. If that bucket has two or more codes, retry with fresh randomness. Otherwise recover its unique code. Nonemptiness, existence of two distinct members and feasibility of a specified code prefix all guess at most two codes and universally check prefix agreement. Hence $O(log L)$ bucket calls plus at most $L$ recovery calls suffice at level two.

For analysis alone take $k=ceil(log_2(2m)) <= K$, $q=2^k$, $x=m/q in (1/4,1/2]$. Each balanced code is alone in this bucket with probability at least
$ q^(-1)(1-(m-1)/q) $
by conditioning on its hit and union bounding collisions. These events are disjoint. By nesting, any nonempty deeper bucket then contains exactly the same code. Thus the probability of a balanced return is at least
$ frac(x(1-x),2) >= 3/32. $
No test for balance is performed. This analysis uses no independence between bucket levels.

*Stopping and cost.* Fix the input. Conditional on the history before any executed attempt, the lower bound still holds. Let $P$ count attempts, possibly infinite. Summing the conditional inequalities for the first $J$ attempts, with unexecuted attempts contributing zero, gives
$ (3/32) bb(E)[min(P,J)] <= bb(E)["balanced returns through " J] <= 3L+1. $
Monotone convergence gives the claimed expectation and almost sure termination. A cap of $32(3L+1)$ attempts gives timeout probability at most $1/3$ by Markov. Return TIMEOUT separately in search mode. Mapping it to rejection in decision mode permits false negatives only.

*Implementation.* Use one two-way work tape with a marked query region and a one-bit answer register. Encode each fixed alternating predicate as quantified Boolean circuit truth by unrolling its polynomial-time matrix for a polynomial step bound with the instance hardwired. Polynomially many witness blocks of the same kind concatenate. Pad missing blocks and invert complemented answers. Construction, copying and evaluation of one candidate at one address each take polynomial work, even by repeated scans of this bounded region. No operation rescans the input. Deterministic update time is polynomial, randomized update time conditionally expected polynomial by geometric retry bounds, without a worst-case guarantee. Drain on early rejection and check EOF, reporting malformed lengths separately. On an overlong stream checking one extra bit suffices. This completes Theorem 1.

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
= Verification and reproducibility
The companion Lean development treats a list of tables as a multiset of descriptions. Repeated functions preserve their multiplicities. Tables are defined on natural numbers and observed only below $N$. They can be extended by zero outside the stream. The checked results include the existence of balanced pivots, the exact replacement predicate, existence of runs, answer correctness and the selection bound. The operational relation records a whole interval of successful predictions in one transition.

The formalization does not implement circuit decoding or quantified queries. Except for the scaled isolation inequality and the complete binary tree mistake count, Sections 2 through 4, machine costs, and the translation from abstract table occurrences to output descriptions remain mathematical proofs. Finite checks enumerate 24,024 stream cases and all Toeplitz seeds, offsets and nonempty code subsets for $L<=3$. These are regression checks. No priority claim relies on them.

*Provenance.* The starting research note MCSP-138 proposed the prefix pivot and independent isolation trials. This reconstruction uses nested Toeplitz buckets and adds the restricted change lower bound. AI assistance was used in proof development, literature search, drafting, programming and formalization. The draft has not undergone external peer review.

= References
+ D. M. McKay, C. D. Murray and R. R. Williams. #link("https://people.csail.mit.edu/rrw/MCSP-MKTP-stoc19.pdf")[Weak Lower Bounds on Resource-Bounded Compression Imply Strong Separations of Complexity Classes]. STOC, 2019. DOI 10.1145/3313276.3316396.
+ N. Littlestone. Learning Quickly When Irrelevant Attributes Abound: A New Linear-threshold Algorithm. Machine Learning 2, 285–318, 1988.
+ L. Stockmeyer. The Complexity of Approximate Counting. STOC, 1983.
+ C. Lautemann. BPP and the Polynomial Hierarchy. Information Processing Letters 17, 215–217, 1983.
+ L. G. Valiant and V. V. Vazirani. NP is as easy as detecting unique solutions. Theoretical Computer Science 47, 85–93, 1986.
+ M. R. Jerrum, L. G. Valiant and V. V. Vazirani. Random generation of combinatorial structures from a uniform distribution. Theoretical Computer Science 43, 169–188, 1986.
+ M. Cheraghchi, S. Hirahara, D. Myrisiotis and Y. Yoshida. #link("https://doi.org/10.4230/LIPIcs.STACS.2021.23")[One-Tape Turing Machine and Branching Program Lower Bounds for MCSP]. STACS, 2021.
