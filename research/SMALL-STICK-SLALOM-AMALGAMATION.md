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

## 5. Next attack: rectangular hitting rather than point localization

The precise target is H(ℵω)=ℵ_(ω+1) with window size ℵ_n,
possibly only for the particular sequences B_n(A) coming
from chosen small-stick catalogues. The latter restricted
version is enough for the Lean transfer and could be weaker.

For a local sequence of λ-sized B_n, choose m(n)>n so that
some chunk of size ℵ_(m(n)) has at least ℵ_(n+1) points of B_n.
Such a chunk exists: otherwise the countable union has size
≤ℵ_n. The possible functions m:ω→ω number at most the
continuum. In the residual case that cost is <κ. Therefore
one can attack the problem by seeking, for each m, a family
of κ slaloms of width ℵ_n hitting infinitely many coordinates
of arbitrary large subsets (size ≥ℵ_(n+1)) of the chunk
alphabets ℵ_(m(n)). This is substantially weaker than capturing
every point sequence; it is not a conclusion of ordinary
ordinal domination. For bounded gaps one may compare the prior
finite-gap localization lemmas, while unbounded m(n)-n is
the unresolved regime. No inference from a scale to this
rectangular-hitting condition is currently justified.

The construction uses no host graph mask; host extensions would
need large mask intersections on the successful levels, not just
containment of the small guesses. The one-sided eventual hitting
property is stronger than the original negative arrow. We do not
assert that an arbitrary negative witness yields this input.

## Verification and sources

The Lean candidates depend on the prior verified ScheduledStick
free-transversal construction. Sections 1 and 3–5 are paper
proofs; only the abstract transfer in §2 is targeted for Lean.
For the original stick theorem and its small-size question see
Garti–Hayut–Shelah, *On a problem of Erdős and Hajnal*,
https://arxiv.org/abs/2502.16625, Theorem 3.3 and the discussion
following it. The small-stick schedule and its almost-containment
variant already occur in repository PRs #7 and #40. The new step
is the infinite-hit product factorization and exact λ-to-κ
reduction of the auxiliary hitting cardinal. No exhaustive
priority review or new external registry submission.
