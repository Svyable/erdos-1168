# No-go theorem for coherent arrays indexed by ordinary PCF scales

2026-12-07. AI-assisted paper proof and abstract Lean candidate.
This corrects the proposed next attack in COUPLED-RANK-OBSTRUCTION.md
§3a: enlarging the nominal windows cannot evade the obstruction
for ordinary increasing finite-successor scale coordinates. No
priority claim, unconditional solution, or registry change.

Let λ=ℵω be strong limit, κ=λ⁺, and let ρ_n be increasing infinite
regular cardinals below λ, cofinal in λ. Let f_α (α<κ) be an
eventually strictly cofinal scale in ∏ρ_n. (Monotonicity of the
scale in α is not needed for the impossibility proof.)
Suppose p_{n,ξ}, ξ<ρ_n, are countable partial binary assignments
on an arbitrary common universe I, possibly much larger than λ.

## 1. The entire ordinary scale-array strategy is impossible

The previously proposed criterion was:
(A) each f_α selects a consistent union of p_{n,f_α(n)} on a tail;
(B) for every total B:I→2 infinitely many n have bounded
    M_n(B)={ξ<ρ_n:p_{n,ξ}⊆B} in ρ_n.

**Theorem.** If (A) holds, there is a total B for which M_n(B) is
unbounded in ρ_n at every sufficiently large n. Thus (B) fails.

Proof. Discard finitely many n so ρ_n>2^ω. These are finite
successor alephs. Define the EFFECTIVE window

    I_n = ⋃_{ξ<ρ_n} dom(p_{n,ξ}).

Its cardinal is at most ρ_n⋅ℵ₀=ρ_n. Therefore the cumulative
effective window J_n=⋃_{i≤n} I_i has size ≤ρ_n. This is automatic
and requires no assumption on the originally specified windows,
their intersections, or the size of I.

For each n let σ_n=ν_n⁺ be the least infinite cardinal with
ρ_n≤2^σ_n. Put δ_n=2^ν_n<ρ_n. The numbers σ_n and δ_n
are nondecreasing. Partition ⋃J_n into new layers
L_n=J_n\⋃_{i<n}J_i. On L_n choose a countable-pattern universal
family H_n of size ≤δ_n, using the small-extension lemma:
|L_n|≤ρ_n≤2^(ν_n⁺). On empty layers use one assignment.

Let H be all total assignments on I formed by choosing independently
from H_n on L_n, with arbitrary values outside ⋃J_n.
Every countable pattern is extended by a member of H, because
its restrictions to the layers can be extended independently.
On I_n, H has at most ∏_{i≤n}|H_i|≤δ_n<ρ_n different traces.
The arbitrary values outside the effective windows do not
affect these traces.

For each trace q of H on I_n whose matching set M_n(q) is
bounded, pick a bound. Regularity gives a single g(n)<ρ_n
bounding all these chosen bounds. Choose α with g<*f_α.
By (A), the selected patterns form a consistent countable
partial assignment on a tail. Pick B∈H extending that union.
At every sufficiently large n, f_α(n)∈M_n(B) and f_α(n)>g(n).
If M_n(B) were bounded, its bound would be ≤g(n), contradiction.
Hence all late matching sets for B are unbounded. QED.

The same argument works if the local supports have size ≤ρ_n,
provided the selected tail union has countable size (or the
universal-extension hypothesis is strengthened to the actual
support size). The countable case is the one relevant to 1168.

If ρ_n merely tends to λ rather than being nondecreasing, permute
the coordinates into nondecreasing order: each finite aleph bound
occurs at only finitely many indices, and the eventual comparison,
tail consistency, and infinitely-many-level condition are invariant
under a permutation of ω. Hence the conclusion is unchanged.
For arbitrary sequences only cofinal in supremum, not tending to λ,
this permutation need not exist; no claim for that generality.

## 2. More general no-go: finite-prefix scale memory

Suppose the selected p_{n,α} is determined by the finite prefix
(f_α(0),...,f_α(n)), rather than only by f_α(n). The effective
window still has size ≤∏_{i≤n}ρ_i=ρ_n (there are at most this
many distinct patterns). Let P_{n,ξ} consist of all possible
patterns at level n whose last coordinate is ξ; each pool may
have multiple patterns.

Define M_n(B)={ξ<ρ_n: some p∈P_{n,ξ} is extended by B}.
Use the same H with <ρ_n traces on the effective window.
For each trace with bounded M_n choose a bound and combine
these into g(n). If every scale row selects a consistent
countable union on a tail, select α above g and B∈H extending
that tail. Its matching-index sets are unbounded eventually
by exactly the proof of §1.

Thus finite-prefix dependence does not rescue the same
sparse-escape criterion. A proposed replacement with pools
must allow >ρ_n distinct patterns at sufficiently many levels,
or weaken the matching-index escape condition itself. Merely
using larger windows, finite history, or a more complicated
encoding of the same finite prefix is inadequate.

## 3. What remains open

This result rules out the factorization through ordinary scale
coordinates plus sparse escape, not all uses of PCF theory.
A signed witness might have matching sets unbounded at every
level but still have no large family of rows simultaneously
matched. The proof supplies one total B with unbounded local
matching sets; it does NOT supply κ scale rows matched by B.
Replacing that assertion by a conclusion about the full reduced
product would be an invalid quantifier exchange.

Possible next direction: work with the exact row-level condition
rather than bounding individual coordinate matching sets.
For fixed pools and chosen rows, investigate which families
of unbounded subsets of the coordinate index sets can arise
simultaneously from one total B, and whether their reduced
products can avoid a large fraction of the selected rows.
A successful argument must go beyond ordinary ordinal
domination. Alternatively use the direct graph/activation-box
route, which is not restricted to signed-pattern witnesses.

The abstract theorem
no_coherent_scale_array_of_small_traces in OmittingChain.lean
proves the trace-space argument assuming a universal H and
trace types of cardinality below each order's cofinality.
The specialization deriving H from effective support sizes
is a paper argument. This also clarifies that the previously
Lean-verified sufficient theorem in PR #49 is correct as an
implication, but its premises cannot be realized with the
ordinary scale parameters at strong-limit aleph omega.

Sources and scope: the universal-extension bound is the
Engelking–Karłowicz-style result proved earlier in Caliber.lean
and CALIBER-AND-COHEN-PRESERVATION.md. For the surrounding
known mathematics see Garti–Hayut–Shelah,
https://arxiv.org/html/2502.16625v2, and the working report
https://erdosproblemaday.com/report/1168. The no-go argument
is elementary and has not undergone an exhaustive priority
or independent mathematical review.
