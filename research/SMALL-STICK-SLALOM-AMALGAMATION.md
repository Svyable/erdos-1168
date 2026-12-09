# Small-stick slalom amalgamation: isolate the missing product principle

2026-12-09 UTC. AI-assisted proof and Lean candidates. No ZFC solution,
strict consistency improvement, or historical priority claim.

Let λ=ℵω and κ=λ⁺. The original full stick catalogue consists of κ
sets of size λ, one of which is contained in every full-sized subset
of κ. This note attacks the need for a **single** λ-sized guess.
Use κ many rows of growing-width windows of smaller guesses instead.

## 1. A concrete two-stage guessing hypothesis

For every n (or after reindexing an infinite cofinal subsequence),
suppose F_n=(S_(n,i):i<κ) is a small-stick family: each S_(n,i)
has size ℵ_(n+2), and every κ-sized A⊆κ contains one of them.
Repetitions are allowed. It follows that for each n and every
full A, the available index set

    B_n(A)={i<κ:S_(n,i)⊆A}

has size κ. Recursively choose κ pairwise disjoint members
contained in A, deleting the union of the earlier choices
(which always has size at most λ). Their indices are distinct.

Define a width-slalom to be a sequence W=(W_n:n<ω) with
W_n⊆κ and |W_n|≤ℵ_n. The missing independent hypothesis is:

    there is a family of at most κ width-slaloms such that
    for every sequence B_n⊆κ, |B_n|=κ, some W satisfies
    W_n∩B_n≠∅ for infinitely many n.                  (WH)

Only infinitely many hits are required, and at each hit ANY
one of the listed indices suffices. This is not ordinary
eventual localization of point-valued functions. Nor does
the definition require a single sequence hitting every
coordinate. No proof of WH in ZFC is claimed.

## 2. Scheduled amalgamation with no full-stick catalogue

**Theorem.** The small-stick families and WH imply a coloring
with no positive monochromatic triangle and the stronger
one-sided eventual hitting property:

    for every A⊆κ with |A|=κ, some t<κ satisfies
    ∀β>t ∃x∈A (x<β and c({x,β})>0).                (TH)

In particular this implies the negative relation of 1168.
For any full A,B there is a positive edge from some earlier
point of A to some later point of B, regardless of whether
A and B overlap.

Proof. Index the width-slaloms W^r by r<κ, with padding.
Each row has at most ℵ_n requirements S_(n,i) for i∈W^r_n.
Its total vertex support is bounded in κ: its cardinality
is at most Σ_n ℵ_n·ℵ_(n+2)=λ, and κ is regular. Choose b_r
strictly above this support.

At vertex β enumerate all r<β by a subset of λ. At level n
activate the rows whose slots are below ℵ_n and with b_r<β.
There are ≤ℵ_n active rows. Their level-n windows contain
at most ℵ_n·ℵ_n=ℵ_n requirements; every requirement
is below β and has size ℵ_(n+2)>ℵ_(n+1).
Thus these windows form a valid scheduled-stick input for
the existing free-transversal construction.

For A full, take W^r hitting B_n(A) infinitely often by WH.
For every β>max(r,b_r), row r is activated at all sufficiently
large n, because its slot is fixed at that β. Choose a successful
n past its activation threshold. Its requirement is contained
in A, and its transversal edge to β has positive color.
This proves TH. The activation threshold can vary with β;
no uniform bound on these thresholds is needed. QED.

The abstract Lean input in SlalomSmallStick.lean is Data:
bounded rows of windows already containing the requirements.
Guesses is precisely the infinite-hit property for those
windows. The construction certifies tail_hits and negative_of_slalom,
conditional on Data and Guesses. Section 1 verifies on paper
that the independent WH hypothesis plus the small-stick families
produce that input.

## 3. Reduce WH to a product problem on λ, not κ

For a cardinal τ≥λ, write H(τ) for the least size of a family
of slaloms W_n⊆τ, |W_n|≤ℵ_n, hitting every sequence of
τ-sized subsets of τ infinitely often. Then

    H(κ)≤κ iff H(λ)≤κ.

Forward: choose a surjection π:κ→λ with each fiber of size κ
(use κ·λ=κ). For any B_n⊆λ of size λ, their inverse images
are full in κ. Project every slalom via π; widths are preserved
and every successful coordinate stays successful.

Reverse: for each β<κ fix an injection e_β:β→λ. For every
sequence B_n of κ-sized sets find β<κ with |B_n∩β|=λ
for all n: choose λ members of each B_n and bound their
countable union by regularity of κ. Apply the λ-slalom family
to e_β[B_n∩β], and pull its windows back via e_β.
Include these pullbacks for every β and every original slalom.
There are at most κ·κ=κ of them, and the same infinitely-many
successes hold. QED.

This reduces the missing principle to a product of sets of
size λ, rather than sets of size κ. An exact numerical comparison
also follows:

    H(λ)≤H(κ)≤κ·H(λ)=H(λ).

The last equality uses the lower bound H(λ)≥κ proved next.

## 4. Sharp elementary bounds and the width barrier

H(λ)≥λ⁺: if at most λ slaloms are given, exhaust their indices
by an increasing sequence J_n of size ≤ℵ_n. Let B_n be the
complement in λ of the union of their nth windows for indices
in J_n. That union has size ≤ℵ_n·ℵ_n=ℵ_n<λ, so |B_n|=λ.
Each given slalom misses all sufficiently late B_n.
Hence no such family witnesses H(λ).

H(λ)≤λ^ω: take all singleton-valued slaloms. Under strong limit
λ=ℵω, λ^ω=2^λ (one inequality by cardinal arithmetic, the other
by coding each subset of λ by its restrictions to the ℵ_n-sized
chunks, each with fewer than λ possible values). Thus

    λ⁺≤H(λ)=H(κ)≤2^λ

in the strong-limit regime. Under local SCH this yields equality
with κ but gives no new consistency case. The real gap is the
upper bound κ when 2^λ>κ.

Moreover, if WH can be witnessed by uniformly bounded widths μ
with μ^ω≤κ, then the small-stick hypothesis of §1 already
implies full stick. Enumerate for each row all choices of one
index from each nonempty window over every infinite subset of
levels. There are at most (max(2,μ))^ω≤κ choices per row.
For each choice take the union of its selected requirements.
Every infinite subset of levels is unbounded in ω, so the union
has size λ. Given full A, choose only successful levels and one
contained requirement at each. Its union is a full stick set.
There are ≤κ such unions overall. In the residual case
2^ω<λ, every fixed μ<λ satisfies μ^ω<κ (the finite-aleph
induction uses bounded countable ranges in a regular successor
and the continuum bound at ℵ₀). Thus growing widths are the
only possibility for this factorization to avoid the ordinary
full-stick problem. This does NOT show that growing-width WH
and small stick are strictly weaker than full stick.

## 5. Decisive obstruction: universal WH is exactly weak point localization

The initial hope that hitting full-sized sets is cheaper than
capturing arbitrary point sequences is false for the **universal**
WH hypothesis. Fix any infinite alphabet τ and partition it into
τ disjoint blocks P_j of size τ (τ·τ=τ). Given an arbitrary point
sequence f∈τ^ω, set B_n=P_(f(n)). For a WH-slalom W define
T_n={j: W_n∩P_j≠∅}. Its width is at most |W_n|. Every hit of W
on B_n is a hit of T on f(n). Conversely a weak point-localizing
family hits any full-sized sets by choosing one point from each.
Hence H(τ) is EXACTLY the infinitely-often point-localization
covering number on the constant alphabet τ, with the same widths.
No cardinal arithmetic beyond infinitude enters the block reduction.

In particular the following PCF obstruction applies even without
the strong-limit hypothesis, whenever continuum < λ=ℵω:

    H(λ) = κ   iff   λ^ω = κ.

The backward implication was already proved in §4, with the
elementary diagonal lower bound. For the forward implication,
assume λ^ω>κ. Use the following standard PCF facts (external
mathematical inputs, not formalized in Lean here):

* A={ℵ_m:1≤m<ω} is progressive, and
  max pcf(A)=λ^ω when 2^ω<λ.
* J_{<θ}[A] is the ideal of subsets C with max pcf(C)<θ
  (including the empty set). It is generated by the PCF generators
  for regular cofinalities less than θ. At a cofinality η∈pcf(A)
  the step from J_{<η} to J_{<η⁺} adds just one generator B_η.
* For progressive A, the product modulo J_{<θ} is θ-directed:
  every family of fewer than θ functions admits an upper bound.

Every infinite subset of A is cofinal in λ and has a reduced
product of cofinality at least κ by the diagonal argument; thus
J_{<κ}[A]=Fin. Since κ∈pcf(A) (the standard aleph-omega-plus-one
scale), J_{<κ⁺}[A] is generated over Fin by a single B_κ.
If preferred, when κ∉pcf(A) simply use B_κ=∅.
The ideal is proper since max pcf(A)>κ. Hence A\B_κ is infinite,
and every infinite subset of that complement is outside
J_{<κ⁺}[A]. Enumerate the complement increasingly as ρ_n; it
automatically satisfies ρ_n≥ℵ_(n+1)>ℵ_n (discarding any finite
prefix is harmless). Write C={ρ_n:n<ω}. By restriction,
J_{<κ⁺}[C]=Fin. The standard PCF directedness theorem now gives
that ∏ρ_n is κ⁺-directed modulo finite.

Suppose a family of ≤κ slaloms on λ weakly captures every point
sequence. Restrict each nth window to ρ_n. Since ρ_n is regular
and the width ℵ_n is strictly smaller than ρ_n, take a strict
ordinal bound g_W(n)<ρ_n for that window (0 if empty).
The ≤κ many bound functions have a common eventual upper
bound f∈∏ρ_n by the directedness just established.
Consequently f(n) is strictly above every point in W_n∩ρ_n
for all sufficiently large n, for each W individually.
No slalom captures f infinitely often, contradiction. QED.

Thus universal WH is impossible in the strong-limit SCH-failure
regime, because there λ^ω=2^λ. It also fails whenever λ^ω>κ
in the nonstrong-limit case with continuum<λ. This does NOT
exclude WH at 2^λ>κ when λ^ω=κ; the two power values can differ
outside the strong-limit case. The result is a sharp threshold
at κ, not an asserted exact value of H in every arithmetic
regime above κ.

This closes the proposed universal product route, but leaves
the genuinely weaker **correlated** version alive: the box
sequences B_n(A) of available small-stick indices all come
from ONE full vertex set A. They cannot be treated as arbitrary
sequences of full index sets. The block-reduction counterexample
is arbitrary and is not shown realizable as B_n(A) for a chosen
catalogue. The remaining task is to exploit that correlation,
not to prove universal WH or to derive it from an ordinary scale.

For comparison, the conditional transfer in §2 only needs
Guesses for the actual row windows, and remains valid.
The universal WH assumption is sufficient but too strong for
the desired strong-limit SCH-failure application.

PCF references: Burke and Magidor, *Shelah's pcf theory and its
applications*, Annals of Pure and Applied Logic 50 (1990),
207–254, https://cris.huji.ac.il/en/publications/shelahs-pcf-theory-and-its-applications/;
Kojman, *The A,B,C of PCF*, https://arxiv.org/abs/math/9512201;
Jech, *Set Theory*, Chapter 24, section on singular cardinal
arithmetic (max pcf and the generator theorem).
No external PCF theorem is asserted to be kernel-certified here.

## 6. Small stick is free in the strong-limit case; local correlation still fails

There is a simple ZFC construction of each fixed-size small-stick
family in §1 when λ is strong limit. For every β<κ cover β by
countably many chunks of size <λ. Include all subsets of each
chunk of size ℵ_(n+2). Each chunk contributes fewer than λ
sets, by strong limit; there are κ chunks overall, so the
catalogue has size ≤κ. Given any full A, choose β with
|A∩β|=λ. Some chunk has at least ℵ_(n+2) points of A
(otherwise the countable union is at most ℵ_(n+1)).
A subset of the required size was included. Hence no extra
small-stick axiom is needed in this regime.

However the natural plan to solve the correlated guessing problem
LOCALLY on each λ-sized bounded region also has a PCF obstruction.

**Local no-go theorem.** Assume 2^ω<λ and λ^ω>κ. Let
(U_(r,n):r<κ,n<ω) be ANY family of windows of subsets of a set
X of size λ, with |U_(r,n)|≤ℵ_n and every member S of the
window of size >ℵ_(n+1). There exists A⊆X of size λ such that
for every row r, all sufficiently late windows have NO member
contained in A.

Proof. Use the regular sequence ρ_m>ℵ_m from §5 whose product
is κ⁺-directed modulo finite. Partition X into disjoint blocks

    P_(m,ξ), m<ω, ξ<ρ_m, with |P_(m,ξ)|=ℵ_m.

This is possible because the total cardinal of the disjoint
union is λ. For f∈∏ρ_m, let A_f=⋃_m P_(m,f(m)).
Each A_f has size λ. If a large requirement S∈U_(r,n) is
contained in A_f, then some point of S must lie in a level
m≥n+2: the union of the chosen earlier blocks has size at
most ℵ_(n+1). This applies despite the fact that S may meet
many different blocks before we know it is contained in A_f.

For each S in each window choose one point in a level m≥n+2
IF such a point exists in S. Requirements with no such point
can never be contained in any A_f. For each row r and level m
collect the labels ξ of all its chosen points in P_(m,ξ),
taken over windows at n≤m-2. The number of labels is at most
Σ_(n≤m-2)ℵ_n<ρ_m (zero for m<2). Take a strict bound g_r(m)
on them by regularity of ρ_m.

Use directedness to choose f∈∏ρ_m eventually above (or equal
to) every g_r. For each r take its own eventual cutoff N_r.
If n≥N_r and S∈U_(r,n) were contained in A_f, its chosen
point at m≥n+2 would have label ξ<g_r(m)≤f(m). This is a
different block from P_(m,f(m)), contrary to containment.
Thus A=A_f defeats every row eventually. QED.

This is a genuine correlated-box obstruction: the target
sets A_f are ordinary subsets of the SAME underlying space,
not arbitrary sequences of index sets. It rules out any
universal local catalogue of the given growing widths and
sizes on λ, including arbitrary overlapping windows. In
particular it rules out the plan of installing one κ-sized
such local catalogue on every bounded initial segment of κ
and demanding that it guess every λ-sized subset there.

The theorem is LOCAL: A_f has size λ, NOT κ. It does not
refute Guesses in §2, which only requires success on κ-sized
sets. Nor does it rule out globally tailored windows that use
requirements spread over many bounded regions. A future
construction must exploit this gap rather than solve the
stronger impossible local problem. For instance, splitting
κ into λ-sized blocks allows local avoidance on each block,
but a large requirement may be a transversal across many
blocks, so the local argument cannot simply be repeated
to obtain a full κ-sized counterexample.

The local obstruction generalizes to arbitrary row number
less than the directedness threshold and arbitrary increasing
finite-aleph widths if requirement sizes force each successful
guess to involve a sufficiently late selected block, so that
the aggregate label width at each block is below ρ_m.
The explicit ℵ_n, ℵ_(n+2) formulation is sufficient here.

## Verification and sources

The Lean candidates depend on the prior verified ScheduledStick
free-transversal construction. Sections 1 and 3–6 are paper
proofs; only the abstract transfer in §2 is targeted for Lean.
For the original stick theorem and its small-size question see
Garti–Hayut–Shelah, *On a problem of Erdős and Hajnal*,
https://arxiv.org/abs/2502.16625, Theorem 3.3 and the discussion
following it. The small-stick schedule and its almost-containment
variant already occur in repository PRs #7 and #40. The new step
is the infinite-hit product factorization and exact λ-to-κ
reduction of the auxiliary hitting cardinal. No exhaustive
priority review or new external registry submission.
