# Hereditary forward-fiber core: an arithmetic-free necessary condition

Status: paper proof and five Lean candidates. No claim of priority or
unconditional negative arrow. Complements the backward sparse-fiber
work #52 and rectangle normal forms #58–59 without modifying them.

Let μ be infinite, κ=μ⁺, and c a witness for the negative partition
relation at κ. For A⊆κ and x∈A write

    F(A,x,n) = {y∈A : x<y and c({x,y})=n+1}.
    C(A) = {x∈A : for every m there is n≥m with |F(A,x,n)|=κ}.

Then for EVERY A⊆κ:

    |A\C(A)| ≤ μ;
    if |A|=κ then |C(A)|=κ;
    C(C(A)) = C(A).

Consequently every full-sized region contains a full-sized subregion
in which EVERY vertex has arbitrarily high positive colors with
full-sized forward fibers inside that very subregion. This holds with
no strong-limit, continuum, SCH, scale, guessing or forcing hypothesis.
The statement is necessary for a witness, not sufficient for existence.

Proof:

1. Any μ-large region (size >μ) can be thinned to a μ-large subset
   avoiding any prescribed finite initial segment of positive colors.
   For a single forbidden color, apply the existing large-star-or-zero
   lemma to the binary coloring obtained by retaining just that color.
   Either the zero set is large or the large star's neighborhood is
   independent in that color (triangle-freeness). Iterate finitely.
   This proves the finite-palette thinning directly without importing
   Erdős–Dushnik–Miller as an extra theorem.
2. Given a μ-large region and m, thin away all colors below m.
   The large-star-or-zero lemma for the original c finds a μ-large
   monochromatic star since no μ-large zero set exists. Its color
   is ≥m. At most μ of the neighbors can be at or below the center
   in the ordinal order. Thus its forward fiber is still μ-large.
3. For each m let E_m consist of x∈A with all forward fibers for
   n≥m of size ≤μ. If E_m were μ-large, step 2 inside E_m would
   produce x∈E_m with a μ-large forward fiber in a color n≥m,
   contradicting its definition in the larger region A.
   Hence |E_m|≤μ. The complement of C(A) is their countable union,
   so has size ≤μ. If A is μ-large, so is C(A).
4. Deleting at most μ vertices cannot shrink any >μ fiber to ≤μ.
   Thus each x∈C(A) still has arbitrarily high >μ forward fibers
   inside C(A). The reverse inclusion is tautological.

## Construction consequences

Any candidate negative witness fails if on even one κ-sized region
κ many vertices have only finitely many colors with κ-sized forward
fibers. In particular a proposed rectangle construction in which
each vertex is a left center in only finitely many large-right layers
cannot succeed, regardless of the small-degree or right-side
intersection structure. This is a forward-fiber restriction; it does
not require large backward fibers at every vertex. There is no claim
that the core yields a witness without a preexisting c.

It strengthens the earlier existence of a single large star, and
avoids the strong-limit counting step needed to extract common
multiple-center rectangles inside the original graph. For a concrete
attack on rectangle construction, require the self-sustaining core
condition on each large restriction and test possible right-side
assignment algorithms against it before attempting full HIT.

The Lean statement works on any linearly ordered V whose initial
segments have size ≤μ, and uses >μ rather than =κ. Cardinal
specialization is immediate at κ=μ⁺. Independent Challenge copies
ZeroOn and the three new definitions; Comparator compares five
theorems and four definitions. No new dependencies, no local Lean
execution or external submission. Exact-head replay must pass.

Sources: the repository's RainbowClique.lean (large_star_or_zero),
PR #52 (backward sparse fibers), PRs #58–59 (oriented rectangle
systems), and Garti–Hayut–Shelah, arXiv:2502.16625.
The elementary star and finite-color arguments are not claimed new
in the literature.
