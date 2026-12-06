# Finite-gap localization: exact reduction, PCF barrier, and SCH-failure model

Date 2026-12-06. Paper proofs; Lean candidate. No priority or resolution of
the unconditional 1168 conjecture. This is a refinement of SHIFT-LOCALIZATION.md.

## 1. Elementary finite-successor localization identity

For any sequence of infinite cardinals μ_n, define r_{n,j}=μ_n^{+j}
and let d be a fixed positive integer. Write D_loc(r_d,μ) for the least
size of a family of slaloms S with S(n)⊆r_{n,d}, |S(n)|≤μ_n, eventually
capturing every f in ∏_n r_{n,d}. Write d(r_j) for the least size of
an eventual dominating family in ∏_n r_{n,j}, with ordinal comparisons.

**Theorem:** D_loc(r_d,μ) = max_{1≤j≤d} d(r_j).

Equivalently, for every infinite bound κ, the left side is ≤κ iff all
d intermediate products have domination families of size ≤κ. No GCH,
strong-limit assumption, monotonicity of μ_n, or PCF theorem is needed.
For d=0 the full-width slalom suffices.

Lower bound: given a slalom cover, restrict each coordinate to the
initial ordinal r_{n,j} for a fixed 1≤j≤d. Its intersection with the
slalom has size ≤μ_n < r_{n,j}. Every successor cardinal is regular,
so this intersection has a strict ordinal upper bound in r_{n,j}.
Taking these bounds gives an eventual dominating family of the same
size. This proves all d inequalities.

Upper bound by induction on d. At d=0 use the full alphabet. At d+1
choose an eventual dominating family G in ∏r_{n,d+1} of size ≤κ.
For each g∈G and n fix an injection e_{g,n}:g(n)→r_{n,d}; such an
injection exists because g(n)<r_{n,d+1}. Given a row f, choose g
eventually strictly above f and encode the tail of f via e_{g,n};
use arbitrary filler values elsewhere. The inductive hypothesis
gives a width-μ slalom S in the smaller alphabet eventually
capturing the encoded row. Its coordinatewise inverse images
under e_{g,n} are width-μ and capture the original tail.
The family of inverse images is indexed by G×the lower cover,
of size ≤κ since κ is infinite. This completes the induction.

This yields a self-contained ZFC theorem with independently meaningful
content even without the Erdős application. The abstract composition
and full finite successor statement are formalized in
Erdos1218/FiniteLocalization.lean (CI pending). The theorem should
have a separate Mathlib-only Challenge before a registry claim.

## 1a. Dual bounding identity and general index ideals

Let B_loc(r_d,μ) be the least cardinal of a family of rows which
cannot all be eventually captured by one width-μ slalom. Let b(r_j)
be the least size of a family with no common eventual ordinal upper
bound in the j-th product. For fixed d>0,

    B_loc(r_d,μ) = min_{1≤j≤d} b(r_j).

Proof of ≤: lift an unbounded family in an intermediate product into
the top alphabet. A slalom capturing all its lifted rows would,
by restriction and successor regularity, give one common eventual
bound in the intermediate product.

Proof of ≥: suppose a family F of rows has size less than all d
intermediate bounding numbers. By induction on d, choose one common
eventual strict bound g in the top product. Encode each row using the
same coordinate injections from g(n) into the lower alphabet, padding
initial failures individually. The resulting family has size ≤|F|.
By induction one slalom captures all encoded rows; pull it back to
capture all original rows. The base d=0 is the full-width slalom.

The two identities can be stated uniformly for any nonempty index set
I and any proper ideal K on I, with "eventually" meaning outside a
member of K. The proofs only use closure of K under finite unions
and regularity of each successor coordinate; the countable length
and finite-exception ideal are not essential. For the dominating
identity take a common infinite cardinal bound on the d families;
finite products of such bounds do not increase it. The bounding
identity requires no cardinal product calculation. This gives a
self-contained theorem about relational invariants, independent of
Erdős 1168. No priority claim; only the countable dominating theorem
is currently implemented in Lean.

### Why the dual does not solve the open problem

A strong unbounded family of cut-code rows in ∏b_n (no slalom
captures κ many of them) need not yield a strong chromatic Luzin
family of shift-graph *vertices* in ∏[θ_n]^2. The cofinality
reduction maps partitions to cuts they respect, not individual
graph vertices to cuts with a membership equivalence. Confusing
the two would reverse the reduction. A direct construction from
a PCF scale needs additional combinatorial work.

## 2. Gap-free parameters give no improvement on SCH

Take λ=aleph_omega strong limit, μ_n increasing cofinal in λ,
b_n<λ and assume μ_n<b_n and μ_{n+1}≤b_n. Then every sufficiently
large finite-index aleph r lies in some interval (μ_n,b_n].
Choose its slot n accordingly. Each slot contains only finitely many
finite-index alephs. Encode the tuple of values at all assigned regular
coordinates in slot n by one element of b_n (finite products of
infinite cardinals ≤b_n have size ≤b_n). Empty slots are harmless.

A width-μ slalom cover of ∏b_n therefore yields an eventual dominating
family on the product of ALL the sufficiently large finite-index
alephs: project each slalom coordinate back to its finite tuple
coordinates, taking strict upper bounds since each regular r>μ_n.
Only finitely many regular coordinates lie in finitely many initial
slots. Eventual coverage therefore implies eventual domination on
the full tail. To get a pointwise cofinal family add all finite
initial modifications, increasing its cardinality by at most λ.

By Shelah's classical PCF theorem, max pcf{aleph_n:n<ω}=2^λ for
strong-limit aleph_omega; deleting finitely many coordinates does not
affect this maximum. Every pointwise cofinal family in that product
must have size at least 2^λ, as its image is cofinal in each
ultraproduct. Source: Jech, Set Theory, Theorem 24.18,
https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/24-the_singular_cardinal_problem.pdf .
Since diagonal avoidance gives D_loc≥λ^+ and the entire product
has cardinal ≤2^λ, we obtain **D_loc(b,μ)=2^λ** for gap-free parameters.
For the lower-bound argument it suffices that a cover size ≥λ^+;
the finite modification cost then does not increase it.

Gap-free parameters satisfying the earlier exact shift-graph reduction
exist: choose μ at a strict successor power jump, set τ=μ^+,
θ=(2^τ)^+, b=2^θ. For the next μ choose the first strict successor
jump at or above θ. It occurs below b, since the power function
cannot remain equal to b up to b (Cantor). This also ensures the
prefix bound. Repeat. Thus a natural gap-free choice accidentally
makes our new cofinality criterion exactly SCH, a limitation, not
a solution. It does not rule out sparse parameters or direct Luzin
constructions.

## 3. Improve the local graph parameters and obtain a three-product criterion

In the independent-cut construction in SHIFT-LOCALIZATION.md,
we only needed θ>2^μ and θ^(μ^+)=θ, not specifically
θ=(2^(μ^+))^+. Choose θ=2^(μ^+) at a strict power jump:
the identity θ^(μ^+)=θ follows immediately by exponent laws.
Under local GCH at μ, μ^+, μ^{++}, we get θ=μ^{++}
and b=2^θ=μ^{+3}. The same exact localization reduction applies.

Let λ=aleph_omega be strong limit, μ_n cofinal, and choose them
sufficiently sparse that θ_n≤μ_{n+1}. If local GCH holds at these
three cardinals, and each of the three products ∏ μ_n^+,
∏ μ_n^{++}, ∏ μ_n^{+3} has eventual domination number ≤λ^+,
the finite-gap theorem gives the required slalom cover. Diagonal
avoidance of the chromatic ideal then proves 1168.

This is a concrete ZFC sufficient criterion in terms of familiar
product cofinalities, not a black-box tcf assumption at only one
coordinate level. It is genuinely weaker than SCH relative to
the forcing result in §4. It does not imply the full open problem.

## 4. The criterion holds in the known SCH-failure model

Read Garti–Hayut–Shelah, [On a problem of Erdős and Hajnal, v2,
25 June 2026](https://arxiv.org/html/2502.16625v2), the paragraph
preceding Claim 2.7 and Claim 2.7 itself (and their §2).
Their forcing P over a ground model V with GCH at λ yields
λ=aleph_omega, GCH below λ, 2^λ=λ^{++}, and a Prikry sequence ρ_n.
Claim 2.7 states that for any name τ_n for an ordinal <ρ_n^{+5}
and condition p, a direct extension q and ground function g_n
exist with g_n(α)⊆α^{+5}, |g_n(α)|≤α^{++} and
q forcing τ_n∈g_n(ρ_n). Their direct order is σ-closed.
Use the published claim as an input; we have not independently
verified the extender forcing proof.

**Derived slalom-cover lemma.** In that extension, set
μ_n=ρ_n^{++}, θ_n=ρ_n^{+4}, b_n=ρ_n^{+5}.
The family
  { (g_n(ρ_n))_{n<ω} : (g_n)_{n<ω} is a sequence in V
       of ground functions as in Claim 2.7 }
is a width-μ slalom cover of the entire product ∏b_n of size ≤λ^+.

Proof: for any name for a row and any condition forcing it to be
a row, apply Claim 2.7 successively to each coordinate name.
Use σ-closure to find one direct extension forcing all the coordinate
memberships. The sequence of the chosen functions belongs to V.
In V every such function is coded by a subset of λ (domain λ,
values sets of ordinals <λ), and the countable sequence of codes
is again coded by a subset of λ. GCH in V bounds the family by
(2^λ)^V=λ^+, preserved by P. The conditions forcing capture by
a member of the displayed family are dense; hence the family covers
every row in the extension, even pointwise, not merely eventually.
Diagonal avoidance gives the matching lower bound λ^+.

The Prikry sequence has enough separation for the prefix bound:
ρ_{n-1}^{+5}<ρ_n in their interleaved-collapse construction;
even if only weak separation were used one can pass to an
appropriately spaced infinite subsequence, as projecting a
slalom cover preserves its bound. Local GCH gives exactly the
three finite-successor steps in §3. Therefore the three-product
criterion is satisfied while SCH fails.

This is a new *derivation from their published forcing estimate*,
not a new consistency theorem for 1168. It suggests their preparatory
iteration to build filter-tail sequences might not be needed for
this alternative proof: the slalom argument only uses GCH in V,
the ordinal-name covering estimate and direct-order closure. But
the existence of P and Claim 2.7 over an unprepared ground needs
a separate audit. Do not claim that preparatory forcing or large
cardinal assumptions have been eliminated until that is done.

## 5. Prior art and next formalization targets

The ordinary localization covering number has extensive precedent:
Kellner–Shelah–Tănasie, Cichoń's diagram and localisation cardinals,
https://doi.org/10.1007/s00153-020-00746-3 (definition of eventual
slalom cover, finite alphabets); generalized regular-cardinal
localization https://doi.org/10.1017/jsl.2023.21 .
The finite-gap proof is elementary, and may be implicit in related
cofinality/covering literature; no priority claim. Shelah's Sh:620
already provides generalized Luzin and coloring-lifting principles.
See previous research ledgers.

Next: independently compare the finite-gap exact statement against
existing localization invariants and formalize it with exact
Challenge/Solution comparator target, separate from 1168's known
variants. Then formalize the shift-graph local base and the
three-product sufficient criterion without appealing to unformalized
PCF or forcing as if they were kernel-checked. Publish precise
mathematical provenance before proposing an upstream variant.
No solved conjecture or registry link should be added to
Google's statement repository until an exact, real entry exists.
