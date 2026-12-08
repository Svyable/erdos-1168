# Oriented large-rectangle normal form and preservation for Erdős 1168

2026-12-07. AI-assisted mathematical arguments. No priority claim or
unconditional resolution. Abstract rectangle extraction, pruning, and
three-intersection transfer are Lean candidates in RectangleCore.lean.
The strong-limit cardinal specialization and forcing arguments below
are paper-only. This follows #50 and the paper arguments in #51/#52;
it does not claim their large-fiber observation as new.

Write λ=ℵω, κ=λ⁺, and assume λ is a strong limit unless specified.
A witness is a coloring c:[κ]²→ω with no positive monochromatic
triangle and no κ-sized zero-homogeneous subset.

## 1. Hereditary ideal-positive oriented rectangles

Let J be any proper κ-complete ideal on κ containing the bounded
sets, and let A be J-positive. For every θ<λ and finite set F of
positive colors there exist disjoint L,R⊆A and n>0 outside F such
that |L|≥θ, R is J-positive, sup L<min R, and c is constantly n
on L×R. In particular this holds for stationarity (J=NS_κ) and
full cardinality (J=[κ]^{<κ}). For θ=0 the conclusion may still
take nonempty L. This generalizes the cardinal rectangle conclusion
of #51 to arbitrary such ideals and avoidance of a prescribed finite
palette. It uses cardinal heredity of the original witness, not
merely absence of J-positive zero sets.

Proof. Choose a regular uncountable τ<λ with θ≤τ. Recursively
choose τ pairwise disjoint center pools D_i⊆A, each of size ≤λ,
using the prescribed-rainbow-endpoint theorem from PR #50 on the
region after removing earlier pools. Each such region has size κ:
the removed union has size ≤λ. For every y∈A\D, where
D=⋃_{i<τ}D_i, each pool supplies an infinite rainbow fan ending
at y. In each pool choose one center with positive color outside F.
Among τ centers, some one positive color n outside F occurs τ
times, by uncountable regularity of τ.

Write D=⋃_{m<ω}D_m with |D_m|≤ℵ_m. By regularity again, τ
of these same-color centers lie in one D_m. Choose their set L.
The collection of all candidate pairs (L,n), with L⊆D_m for
some m, |L|≥θ, L nonempty, and n outside F, has size at most

    Σ_{m<ω} ℵ₀·2^{ℵ_m} = λ.

This is the only strong-limit trace counting required; one may
instead assume the actual candidate catalogue has size ≤λ.
Since |D|≤λ, the bounded initial segment through sup D is
J-small. Set A'=A\(sup D+1), which is J-positive. The sets

    R_(L,n)={y∈A': ∀x∈L, c({x,y})=n}

cover A'. By κ-completeness, some R_(L,n) is J-positive.
The left and right sides are ordinally separated as required.
QED.

The abstract positive_rectangle_of_catalogue theorem expresses the
last step using monotonicity of Pos and a union-splitting premise.
Forcing and stationary specialization are not included in its
Lean statement. The pool construction is available in the prior
prescribed-endpoint theorem and the paper argument above.

## 2. Lossless rectangle-core pruning

Fix any 0<θ<λ. For a coloring c (not necessarily a witness), retain
a positive edge in its original color precisely when it lies in
some complete monochromatic rectangle L×R with |L|≥θ, |R|=κ,
and disjoint sides. Change all other edges to zero. Call this
coloring C_θ(c).

Every certifying rectangle survives intact, so C_θ is idempotent.
It never introduces a positive monochromatic triangle.

For any c without positive monochromatic triangles and any A⊆κ
of size κ, the following are equivalent:

* c has a κ-sized zero subset of A;
* C_θ(c) has a κ-sized zero subset of A.

Forward is immediate by edge deletion. For the converse let B⊆A
be κ-sized and zero in C_θ(c). If c had no κ-sized zero subset
of B, the argument of §1 applied inside B would supply a rectangle
entirely inside B, which is retained, contradiction.

The same holds if pruning requires ordinal separation of the
certifying rectangles: the rectangle found in §1 is separated.
It also holds for every restriction of c to a subset of its
positive palette, by applying the result to that restricted
coloring. In particular a witness can be normalized at ANY fixed
θ<λ without losing its witness property, and the normalized graph
has every positive edge inside a rectangle in that very graph.
This is a lossless reduction for full-cardinality independent
sets, not a claim that all θ-cores have a common witness in their
intersection. Indeed in the EHR bounded-back-degree construction,
if the n-th positive color has ≤ℵ_n predecessors at each vertex,
no separated κ-right rectangle of that color has left size
>ℵ_n: pick any right endpoint above all left endpoints.

## 3. Exact oriented rectangle-system construction

For each n<ω take a family of rectangles (L_{n,i},R_{n,i}) with
all points of L_{n,i} strictly below all points of R_{n,i}.
Empty rectangles may be omitted. Impose, independently at each
color n, the following rule for all (not necessarily distinct)
indices i,j,k:

    L_i∩L_j ≠ ∅ and R_i∩L_k ≠ ∅ and R_j∩R_k ≠ ∅
    must never hold simultaneously.                     (RC)

This is an exact characterization of triangle-freeness of the
union of rectangle edges at that color. Given a triangle x<y<z,
the edges xy,xz,yz are supplied by rectangles i,j,k respectively,
giving witnesses to the three intersections. Conversely, witnesses
x,y,z to these intersections have x<y<z by separation and form
a triangle.

The global requirement is simply:

    for every A⊆κ of size κ, some rectangle (of some color)
    has both A∩L and A∩R nonempty.                       (HIT)

Color each pair by the first index of a rectangle layer in which
it is an edge, plus one; absent pairs get zero. RC rules out
positive triangles, HIT rules out κ-sized zero sets. Thus these
conditions give a negative relation at any κ.

At strong-limit λ=ℵω, §1 and §2 show the following EXACT
equivalence: a negative witness exists iff such a system exists
with every nonempty rectangle having |L|≥θ and |R|=κ, for any
one fixed θ<λ. For the reverse direction use the preceding
construction. For the forward direction choose all separated
monochromatic rectangles of the required sizes in each color.
There are at most κ pairs of vertices, so it suffices to choose
one certifying rectangle for each edge in the separated core.
Each chosen rectangle is inside the original color, hence RC.
Their union covers the core, hence HIT. The index set in each
color can therefore have size ≤κ (empty padding is harmless).

This is a direct construction target that does not require
countable supports per vertex or signed pattern Knaster failure.
The remaining problem is to construct the rectangles with
RC and HIT in ZFC. No such construction is asserted here.

## 4. A real restriction on rectangle constructions

For a fixed color, whenever two nonempty right sides intersect,
their cross-role intersections are empty: R_i∩L_k=∅ and
R_k∩L_i=∅. To see the first, take j=i in RC; L_i is
nonempty and R_i∩R_k is nonempty. Exchange i,k for the other.

Consequently every subfamily with pairwise intersecting right
sides is globally bipartite: the union of its left sides is
disjoint from the union of its right sides. This applies in
particular to families whose right sides lie in a common proper
filter, and to families pierced by one common point.

Suppose each color's right-side catalogue can be partitioned
into at most μ pairwise-intersecting subfamilies, for one infinite
μ with 2^μ<κ. Then the union of all rectangle graphs is covered
by ≤μ bipartite cuts. Assign each vertex its membership vector
in all their left unions. There are at most 2^μ vectors, and
each fiber is independent in every rectangle. Since κ is regular
and 2^μ<κ, some fiber has size κ: HIT fails.

The same conclusion holds if this bound is available only
after discarding finitely many colors, by first thinning to a
κ-sized subset independent in those colors, using the classical
Erdős–Dushnik–Miller relation. It also applies to restrictions
of all sides to a given κ-sized set, omitting rectangles whose
restricted side is empty. Thus in any witness, on EVERY
κ-sized set and outside EVERY finite palette, the right-side
intersection complexity of the restricted catalogue exceeds
each fixed finite-aleph bound μ (when λ is strong limit).
This rules out a uniform bounded family of filters, a uniform
bounded piercing set per color, and uniformly few intersecting
right-side classes. It does not rule out varying unbounded
complexity across colors or filter-tail methods with genuinely
different local parameters.

## 5. A rectangular preservation principle

The hereditary rectangle property also gives a weaker-form
sufficient preservation criterion than the usual κ-Knaster
argument (logical implication only; no strictness/model
separation is asserted).

Fix θ with 0<θ<λ in a strong-limit ground model. Suppose forcing
P preserves regular κ and satisfies the following ground-model
property:

    every κ-sized set of conditions contains a κ-sized subset
    whose incompatibility graph contains no complete bipartite
    K_{θ,κ} on disjoint sides.                           (RK)

Then P preserves EVERY ground-model negative witness at κ.
To prove this, suppose p forces a κ-sized zero set. Recursively
choose κ distinct possible ground vertices α and p_α≤p forcing
their membership. This is possible because a set forced to
have size κ cannot be exhausted by fewer than κ ground vertices.
If a condition occurs κ times it already forces a ground
κ-sized zero set, a contradiction. Otherwise regularity permits
thinning to κ distinct conditions. Positive edges between
their vertices imply incompatibility of the corresponding
conditions. Apply RK and pull its κ-sized subfamily back to a
κ-sized ground vertex set A. By §1 that A contains a positive
monochromatic K_{θ,κ}. Its conditions form the forbidden
incompatibility rectangle. Contradiction. Positive triangles
cannot be newly created because the coloring and each finite
triple of ordinals are ground-model objects.

Every κ-Knaster forcing has RK. This argument does not prove
that any non-Knaster forcing has RK at κ=λ⁺, nor that an
arbitrary κ-cc forcing has it. A useful independent model
target is to establish RK for an explicit cardinal-arithmetic
changing forcing that is not known to be κ-Knaster, or prove
that RK collapses to Knaster in a relevant class of posets.
This might preserve a witness in a new arithmetic regime,
but remains separate from the unconditional ZFC question.

## 6. Next mathematical target and provenance

The direct rectangle system avoids the already closed ordinary
PCF scale-array route (#53). Seek a family of large right sides
with increasing intersection complexity, and assign bounded
earlier left sides subject to RC. Unlike a generic sufficient
condition without a converse, the large-rectangle criterion is
equivalent to existence of a witness in the strong-limit case;
its feasibility is still the hard part. For the nonstrong-limit
case the strong-limit catalogue bound needs replacement.

Prior work: the cardinal rectangle lemma and coherent block
arguments in PR #51, the exact sparse-fiber test in PR #52,
and the abstract triangle-amalgamation transfer in PR #19 are
close antecedents. For general background see
Garti–Hayut–Shelah, [On a problem of Erdős and Hajnal, v2]
(https://arxiv.org/html/2502.16625v2), especially §3, and
[the working report](https://erdosproblemaday.com/report/1168).
The current open status and known conditional cases are unchanged.
No exhaustive novelty search or independent referee review is
claimed. CI verifies the abstract Lean declarations, not the
paper-level cardinal or forcing specialization.
