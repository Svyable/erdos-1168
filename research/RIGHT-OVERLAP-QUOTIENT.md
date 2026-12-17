# Right-neighborhood quotient geometry: exact construction and overlap barrier

2026-12-08 UTC. AI-assisted paper arguments. No claim of priority,
independence or unconditional resolution. The abstract signed-label
and cutoff transfer lemmas in RightOverlap.lean are Lean candidates.
Concrete quotient, disjointification and ideal arguments are paper-only.

Let λ=ℵω, κ=λ⁺, and let a witness mean a coloring of [κ]² by ω
with no positive monochromatic triangle and no κ-sized zero set.
The prior rectangle normal form (#58) and block-expanded stars (#59)
are closely related. This note removes the strong-limit assumption
from a different representation, by working modulo small sets.

## 1. Lossless large-star reduction on the same vertices

For each vertex x and positive color n define the forward neighborhood
R_n(x)={y>x:c({x,y})=n}. Delete every positive edge xy with x<y for
which |R_n(x)|<κ. The resulting coloring c* is again a witness.

Indeed each vertex has at most λ earlier vertices, and the deleted
outgoing edges at x number at most ω·λ=λ. Hence the graph E of all
deleted edges has maximum degree ≤λ. On any A of size κ, recursively
select κ vertices avoiding all previously selected vertices and
their E-neighbors: at each stage <κ, the forbidden set has size ≤λ.
The selected set is E-independent. If A were zero in c*, the selected
set would be zero in c, impossible. Positive triangles cannot be
introduced by deletion. This also proves the same-coloring hereditary
equivalence of full zero-set existence under deletion of any relation
of maximum degree ≤λ, without a strong-limit assumption.

Every surviving forward neighborhood is either empty or has size κ.
On every edge x<y of color n, the two surviving forward neighborhoods
are disjoint, since a common later neighbor would close a triangle.

## 2. An exact quotient-star construction target

Let B=P(κ)/[κ]^{<κ}, the Boolean algebra modulo small subsets.
Assign arbitrary labels b_n(x)∈B for x<κ and n<ω; choose one
representative R_n(x) for each, empty for the zero label.

Define a tentative relation on ordered pairs x<y by

    y∈R_n(x) and b_n(x)∧b_n(y)=0.                      (Q)

There is no requirement that all right sets be literally disjoint
when their meet is zero. There is a club C⊆κ on which all tentative
relations are triangle-free. For each x<y and n whose meet is zero,
choose a bound d_n(x,y)<κ for R_n(x)∩R_n(y); regularity makes each
small intersection bounded. Take the club of closure points of
these countably many functions of pairs: for z∈C and x,y<z,
d_n(x,y)<z whenever defined. The existence follows by the ordinary
closure iteration for maps κ²→κ at regular uncountable κ.
If x<y<z in C form a triangle, the edge xy gives zero meet and
the other two edges place z in the bounded intersection, impossible.

Consequently the following is an exact equivalent of existence of
a witness, valid at any infinite successor κ=λ⁺:

    There are labels and representatives such that every A⊆κ
    of size κ contains x<y and n satisfying (Q).

Necessity follows from §1 by using the surviving forward neighborhoods
as representatives. Sufficiency is the club argument, followed by
increasing enumeration of C and least-adjacency coloring.

The condition is invariant under changing any representatives.
For each x,n the symmetric difference of old and new representatives
is bounded. Take a club C' closed under these bounds as well.
On pairs x<y in C', membership in the two representatives agrees,
so the new relation hits every full-sized subset of C'. This is
sufficient for a witness (reindex C'). If the condition is phrased
on the original whole κ, exact representative invariance of the
whole-κ condition is NOT asserted: one can change bounded initial
parts and break edges on κ\C'. The invariant formulation is
existence of a full-sized club on which the hitting condition holds.
For one fixed club of closure, the proof needs only hitting on that
club. For construction it suffices to find right-label sequences
and verify (Q) on every full set, with triangle-freeness automatic.

This avoids the three-rectangle role-cycle constraint by using one
right set per vertex per color and the zero meet test. It leaves an
honest combinatorial problem in the quotient Boolean algebra. A
large-set hitting construction in ZFC has not been obtained.

## 3. Overlap chromatic number: a signed compression barrier

For a fixed n, consider the nonzero right classes b_n(x) arising
from the normalized coloring of §1. Form their overlap graph O_n:
distinct classes are adjacent when their meet is nonzero.
There are at most κ classes. Suppose for each n the overlap graph
is ν-colorable, for one infinite ν, and assume

    2^ν ≤ λ and κ ≤ 2^(2^ν).                         (A)

Then the original coloring cannot be a witness.

Proof. For each n and each color class of O_n, enumerate its
representatives in an order of type at most κ. Their pairwise
intersections are small. Remove from each representative the union
of its intersections with earlier representatives in that class.
There are at most λ earlier indices at each step, each intersection
of size ≤λ; the removed part is small. Thus within each of the ν
classes the resulting representatives T_(n,i) are actually disjoint,
and T_(n,i) still represents b_(n,i).

At vertex x with nonempty R_n(x), let i_n(x) be its class.
Retain only edges x<y with y∈R_n(x)∩T_(n,i_n(x)).
At most λ outgoing edges per vertex are lost, across all n;
the incoming degree is at most λ as before. The lossless deletion
argument of §1 applies. For each vertex, assign positive signed
labels (n,i_n(x)) whenever the class is nonzero. Assign negative
labels (n,i) for each T_(n,i) containing that vertex, except its
own positive label at level n. These signs are disjoint by definition.
There are at most ν negative labels at each level (one per
disjoint family), so total support ≤ν. The label alphabet has
size at most κ.

Each retained edge xy of color n, with x<y, creates an opposite-sign
collision: x has positive label (n,i_n(x)); y lies in its disjointified
representative. This label cannot be y's own positive label, since
R_n(x)∩R_n(y)=∅ for an actual edge, whereas equality of nonzero
classes would give intersection of size κ. Thus y has the negative
label as desired.

By (A) the earlier universal-extension theorem (Caliber.lean,
simultaneous_extension) gives a common assignment extending a
κ-sized subfamily of these signed labels. That subfamily is
independent in all retained colors. Thin it further to a κ-sized
independent set in the error graph of deleted edges, contradicting
the witness. QED.

This proves more than an obstruction to literal disjoint partitions:
bounded errors, different representatives of the same class, and
overlaps of small cardinality are all allowed.

In particular, in the residual non-strong-limit case
2^ω<κ and λ not strong limit, choose ν=ℵ_(m-1), where ℵ_m is
the first finite-index aleph with 2^ℵ_m≥λ. As in the earlier
caliber note, König gives 2^ℵ_m≥κ and minimality gives 2^ν<λ.
Cantor gives ℵ_m≤2^ν, hence κ≤2^(2^ν).
Consequently a witness has, on every κ-sized induced region,
and outside every finite palette, a color whose overlap graph
requires more than ν colors. To obtain the finite-palette claim,
first thin to a full independent subset in the discarded colors
by Erdős–Dushnik–Miller, then normalize forward stars on that
subset. The assertion about every region is understood with
neighborhoods recomputed inside the region (the proof cannot
assume that restrictions of large neighborhoods remain large).
No conclusion about all the original overlap graphs on arbitrary
restrictions is asserted.

At strong-limit λ, (A) fails for every ν<λ, so this specific
compression theorem is not an obstruction in that regime.
For ν=ω and ν-colorable overlap graphs, the compressed system
gives a countable signed witness if a witness existed, using the
same label collision argument and the previous signed transfer.
Its alphabet has size ≤κ, not necessarily λ; no stronger
alphabet claim is made.

## 4. A dual positive-ideal route and its scope barrier

Let κ be regular uncountable and J a proper κ-complete normal
ideal on κ containing bounded sets. For every single triangle-free
graph and every J-positive A, there is a J-positive independent
subset of A. If a vertex x∈A has J-positive forward neighbors
within A, those neighbors are independent. Otherwise all these
forward neighborhoods are J-small, and their diagonal union is
J-small by normality. Delete that union from A; the remainder
is positive and independent. In fact the same proof works
for any edge relation of bounded finite clique number by induction
on the clique bound.

Thus in the quotient forcing P(κ)/J the conditions represented by
independent sets for any one triangle-free graph form a dense
downward-open subset (downward modulo J, by taking subsets and
discarding a small exceptional set). If the quotient is countably
distributive, countably many such dense open requirements admit a
common positive condition. More explicitly, choose a positive
representative A and independent B_n with A\B_n∈J for each n.
Delete ⋃_n(A\B_n)∈J. The remainder is positive and independent
in all colors. This proves the positive partition relation, not
the negative relation, under that ideal hypothesis.

A hypothetical model of such an ideal at ℵ_(ω+1) would therefore
give the opposite of the known GCH negative relation, establishing
relative independence. However there is a serious known barrier:
Tsukuura, *On semiproperness of Namba forcings and ideals in
Prikry extensions*, Fund. Math. 271 (2025), Lemma 2.13, shows that
a normal fine uniformly μ⁺-complete μ⁺⁺-saturated ideal in the
relevant successor setup forces cofinality of μ⁺ to equal cf μ.
In particular a normal uniform saturated ideal on μ⁺ with cf μ=ω
has a quotient adding a new countable cofinal sequence, so it is
not countably distributive. See
https://doi.org/10.4064/fm231119-23-6 and
https://arxiv.org/abs/2311.11498.
This excludes the standard saturated ideal approach, not every
normal ideal. No existence theorem for the required nonsaturated
ideal has been found; no consistency claim is made. A weaker
hypothesis limited to the dense requirements coming from
triangle-free graphs would suffice, but its actual consistency
requires separate work. Do not confuse no-new-reals distributivity
with no-new-countable-ordinal-sequences distributivity.

## 5. Next explicit construction target

The quotient-star criterion in §2 is the direct negative route.
The overlap compression in §3 says the relevant right sets must
carry nontrivial Boolean intersection geometry in the nonstrong
limit regime. Try building labels using strong colorings, but the
zero-meet condition must genuinely coincide with the required
membership on some pair in every full set; a strong coloring alone
does not guarantee this. Related background: Eisworth, *Getting
more colors II*, JSL, https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/getting-more-colors-ii/0BBD470F1D1B23FBBD936A8A5B58B544, and Garti–Hayut–Shelah,
https://arxiv.org/html/2502.16625v2.
No claim that either source contains this quotient-star argument.

The local Lean theorem right_triangle_free and the selected-label
transfer check the combinatorial triangle argument with an explicit
cutoff premise. independent_of_small_signed_labels checks the
universal-extension step of §3. The club existence, overlap
disjointification, graph thinning and ideal forcing conclusions
above are paper arguments, not kernel-certified claims.
