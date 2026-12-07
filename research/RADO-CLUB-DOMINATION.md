# Erdős–Rado chromatic envelopes are club filters

AI-assisted research, 2026-12-06. Paper theorem and Lean candidates; no
priority claim, no unconditional solution of Erdős 1168. The local
graph is the classical Erdős–Rado graph of 1960, not a new graph.

Let θ=μ⁺ for infinite μ, let G be the graph on θ³ with directed
edge p→q exactly when p₀<q₀ and p₁<q₀<p₂<q₁. Symmetrize.
This is the graph already formalized in RadoReduction.lean. Let
J_μ be the ideal of subsets inducing graphs of chromatic number ≤μ.

**Theorem (paper).** cof(J_μ,⊆) = d_θ, the generalized dominating
number on θ^θ modulo bounded sets. Moreover a cofinal family
of chromatic envelopes for just the independent sets already
requires d_θ members. This replaces the crude upper bound 2^θ
in the previous two-product criterion by an exact cardinal
characteristic, which may consistently be smaller.

## 1. Bounded-fiber structure of independent sets

For independent I⊆θ³ call (a,b) tall if its third-coordinate
fiber is unbounded in θ; call a rich if its set of tall b is
unbounded in θ. The rich a form a bounded set. Otherwise choose
rich a, tall b>a, rich d>b, c>d in the (a,b)-fiber, tall e>c
in the d-fiber, and f>e in the (d,e)-fiber. Then (a,b,c)→(d,e,f)
is an edge inside I, contradiction.

Thus choose a* bounding rich first coordinates. For a>a*, choose
F(a) bounding tall b. For b>F(a), choose G(a,b) bounding the
third-coordinate fiber. Extend F and G arbitrarily elsewhere.
Every (a,b,c)∈I satisfies

    a≤a* OR b≤F(a) OR c≤G(a,b).

This is the exact bounded-fiber statement in the Lean candidate
independent_fiber_envelope.

## 2. A club-indexed cofinal base

For a club C⊆θ, partition θ into the initial interval below min C
and intervals [γ,γ') between consecutive points of C. Such blocks
are convex, each has cardinal ≤μ, and their ordered index set has
size θ. Define H_C⊆θ³ to contain:

* all non-increasing triples (those not satisfying a<b<c);
* all triples with a<min C;
* all increasing triples for which a,b lie in the same C-block
  or b,c lie in the same C-block.

Given an independent I, choose a club C of simultaneous closure
points for F and G, with min C>a*. Specifically for δ∈C require
F(a)<δ for a<δ and G(a,b)<δ for a,b<δ. Such closure points form
a club by regularity of the uncountable θ, using countable
iterations of bounded suprema. If an increasing (a,b,c)∈I has
a≥min C, and b≤F(a), the next C boundary above a is >b, so
a,b are in the same block. Otherwise c≤G(a,b), and the next
boundary above b is >c, so b,c share a block. Hence I⊆H_C.

**Claim: χ(G[H_C])≤μ.** Use finitely many disjoint palettes:

1. Triples with a≥b are independent (no incoming edge).
   Triples with b≥c are independent (no outgoing edge).
2. Increasing triples with a<min C are colored by a; the
   bounded set of choices has cardinal ≤μ.
3. Increasing triples with all three coordinates in one block
   are colored by an injective label of a within that block.
   An edge between such triples forces both first coordinates
   into the same block and makes them distinct.
4. For remaining increasing triples with first two coordinates
   in one block, map (a,b,c) to the ordered pair (block(a),
   block(c)). An edge p→q forces q₀<p₂<q₁ with q₀,q₁ in one
   block, hence block(p₂)=block(q₀). Their images are joined in
   the shift graph on the ordered block indices.
5. For remaining increasing triples with last two coordinates
   in one block, use the ordered pair (block(a),block(b)).
   An edge p→q forces p₁<q₀<p₂ within p's last block, so
   block(p₁)=block(q₀), again a shift edge.

The shift graph on θ has a proper coloring with μ colors:
inject block labels into 2^μ (Cantor), and color an ordered
pair by the first differing bit coordinate and its first
endpoint's bit. Consecutive pairs sharing an endpoint cannot
receive the same color because the common endpoint would have
opposite bits. Thus each palette has size ≤μ, and finitely
many palettes still use μ colors.

Every μ-colorable H is a union of at most μ independent sets.
Apply §1–2 to each and intersect the corresponding clubs (μ<θ).
Since D⊆C implies H_C⊆H_D, the intersection yields H⊆H_D.
So {H_C:C club} is cofinal in J_μ.

## 3. Independent test sets recover the club order

For a club C define I_C as all increasing triples (a,b,c)
such that a,b lie in the same C-block and c∈C. This is independent:
if p→q, then q₀<p₂<q₁, with p₂∈C, whereas q₀ and q₁ lie
in the same C-block, impossible.

If I_C⊆H_D for clubs C,D, then D without its least point is
contained in C. Indeed, suppose d∈D\C and d>min D. The
C-block containing d has a left boundary γ<d (or is the
initial interval). Choose a<d in this block with a≥min D:
take max(γ,min D) if γ exists, otherwise min D. Let b=d.
Choose c∈C at or above the next D point after d. Then
(a,b,c)∈I_C, but its three coordinates lie in distinct
D-blocks and a≥min D, so it is outside H_D.

Thus for ANY family of μ-colorable envelopes that contains
every independent set in some member, choose clubs D indexing
cofinal envelopes for its members. The tails D\{min D}
form a cofinal family of clubs under reverse inclusion.
Conversely a cofinal family of clubs produces a cofinal family
of H_C. Therefore the minimum envelope family size and
cof(J_μ) both equal the cofinality of the club filter.

The equality of the latter with d_θ is classical (see Cummings–
Shelah, "Cardinal invariants above the continuum", and
[Generalised pseudointersections](https://doi.org/10.1002/malq.201800084)).
For completeness, f↦C_f (club of closure points) turns
eventual domination into reverse containment modulo a bounded
initial segment. Conversely a club refining C_f modulo bounded
sets gives a dominating function α↦the next club point above α,
with strict inequality eventually. Passing from almost containment
to actual containment only adds θ many tails per club;
d_θ≥θ⁺ by the elementary diagonal argument on θ functions.
This proves the exact equality, including the independent-test
lower bound. No local GCH assumption.

## 4. Direct consequence for Erdős 1168

Let λ=ℵ_ω and κ=λ⁺. Choose cofinal μ_n<λ with μ_n≥ℵ_n
and θ_n=μ_n⁺. Suppose there is a κ-sized family of sequences
of clubs C_α(n)⊆θ_n such that for every sequence of clubs
D_n⊆θ_n some α has C_α(n)⊆D_n for infinitely many n.

Then N(κ) holds, i.e. κ ↛ (κ,(3)_ω)².

Proof: for each α,n color H_{C_α(n)} properly with μ_n colors
and take the family of independent color classes. Each independent
projection D'_n is contained in some H_{D_n} by §2. A refinement
C_α(n)⊆D_n gives containment of D'_n in the union of the
independent classes of H_{C_α(n)}. The previously proved scheduling
argument works with containment in a union of μ_n independent
entries, not just exact set membership: avoid the union of all
active entries, and take a hit beyond the activation point.
This generalized transfer is the Lean candidate
negative_of_independent_cover_slaloms.

In fact the club-sequence condition is equivalent to the existence
of a κ-sized family of μ_n-colorable envelope sequences capturing
every independent sequence by containment infinitely often.
For the reverse, apply §2 to each envelope and §3 to the
independent tests I_{D_n}; delete the first point of each
resulting club. This is an exact reduction for this envelope
method, not for all possible 1168 witnesses.

**Improved two-product corollary.** In PR #17 the hypothesis
2^{μ_n⁺}=μ_n^{++} can be replaced by

    d_{μ_n⁺}=μ_n^{++}.

Keep the two eventual domination assumptions on ∏μ_n⁺ and
∏μ_n^{++} from that theorem. Choose a reverse-inclusion
cofinal club family of size μ_n^{++} at each coordinate.
The finite-successor localization lemma yields κ many
width-μ_n slaloms on their indices. Replace every local
slalom by the intersection of its clubs, which is a club
since μ_n<θ_n. Eventual capture of index sequences yields
the refinement property above. This is a genuine weakening
of the local power assumption: d_θ=θ⁺<2^θ is relatively
consistent at regular uncountable θ (Cummings–Shelah; see
also the abstract of [Higher Independence](https://arxiv.org/abs/1909.11623)).
We do NOT claim the simultaneous two-PCF-product hypotheses
hold in those models; that is the remaining task.


### A separate non-strong-limit criterion with no PCF assumptions

If λ^ω=κ and d_{θ_n}≤λ along any cofinal sequence of
successor cardinals θ_n=μ_n⁺<λ (with μ_n≥ℵ_n after thinning),
then N(κ) holds. Indeed, choose a cofinal club family of size
d_{θ_n} at each n. The full countable product of these bases
has size ≤λ^ω=κ and refines every club sequence at *every*
coordinate. Apply §4. Neither local GCH nor a hypothesis on
2^λ or 2^{θ_n} is required. This condition can target the
non-strong-limit region, where d_{θ_n} may be small even
when the powers 2^{θ_n} are above λ.

In a countably distributive cardinal-preserving extension of
a GCH ground model, λ^ω=κ remains true because the set of
countable sequences of ordinals below λ is unchanged.
Consequently any such extension with cofinally many bounded
generalized dominating numbers satisfies N(κ), even if all
its local powers exceed κ. This identifies a concrete forcing
target different from the large Cohen products of §5 (which
have large dominating numbers). Generalized Hechler forcing
and Easton products of generalized cardinal-invariant
forcings are relevant; see [Generalized tower spectra](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/generalized-tower-spectra/908538269C4A4E578732D2F0B9552BA5)
and the Cummings–Shelah work cited there. We have not verified
a simultaneous forcing realization of the new hypotheses.

## 5. Test the constant large Cohen-product residual model

Assume the cardinal-preservation and support-counting facts M0
of PR #20's IN-EXTENSION-WITNESSES.md for the full-support
product ∏_{1≤n<ω} Add(ℵ_n,Θ) over GCH, Θ=κ⁺:
the product is Θ-cc, each condition uses ≤λ coordinates,
all cardinals are preserved, and 2^{ℵ_n}=Θ for n≥1.

Then d_{ℵ_n}=Θ for every n≥1. Given ≤κ functions ℵ_n→ℵ_n
in the extension, their joint name (a relation of size ≤κ)
uses ≤κ Cohen columns in each block by the Θ-cc and the
support count. Choose a fresh column in block n. Identify
its binary generic with a function on θ×θ (ground bijection).
For α<θ define f(α) as the first β where the bit (α,β) is 1.
For every given h in the complementary-coordinate intermediate
model and every bound δ<θ, the fresh-factor conditions
forcing f(α)>h(α) for some α≥δ are dense: pick an unused
row α and set all bits through h(α) to zero, then the next
to one. This requires fewer than θ bits; the extension is
a ground condition even though h is in the intermediate
model (only the ordinal h(α) is used). Hence f escapes
every listed function. The trivial upper bound d_θ≤2^θ=Θ
gives equality. This proof uses only the indicated standard
forcing facts, not a claimed Lean forcing formalization.

Consequently the club-envelope criterion in §4 also fails in
that model, despite allowing arbitrary μ_n-colorable covers
rather than exact independent-set entries: for each n choose a
club not refined by any of the ≤κ proposed clubs at that n.
Equivalently choose the independent test I_C at each coordinate.
The direct row-avoidance construction and N(κ) remain undecided.
This is a method obstruction, not evidence for the positive arrow.

## Verification and open work

The Lean file isolates the bounded-fiber structure and the
generalized scheduling implication, with named axiom printouts.
The local club cofinality theorem, exact test-set recovery,
PCF composition, and Cohen-product computation are paper
proofs awaiting independent review and further formalization.
No Palomar or upstream target changed. Prior art for the
graph is [Erdős–Rado (1960)](https://www.renyi.hu/~p_erdos/1960-01.pdf);
the earlier product lifting is [Garti–Hayut–Shelah, §2](https://arxiv.org/html/2502.16625v2).
The precise chromatic-ideal calculation is priority-unverified.

Next attack: investigate simultaneous d_{θ_n}=θ_n⁺ and
κ-scales on the two required regular products, or directly
construct a row family avoiding the club envelopes without
requiring a cofinal club-sequence family.
