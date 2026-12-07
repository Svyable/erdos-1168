# Rowwise free-box cover: a flexible sufficient condition for #1168

Status: candidate Lean proof, exact-head replay pending. No claim of an
unconditional solution, independent priority or a strictly weaker axiom.

Write λ=ℵω, κ=λ⁺. On each X_n take any symmetric irreflexive
triangle-free graph. A fixed family H_a(n) of envelopes has |A|≤κ.
Require only:

(Avoidance) For every n and B⊆A of size ≤ℵ_n there is a point of X_n
outside all H_a(n), a∈B.

(Rowwise cover) For every box ∏D_n with independent coordinate sets D_n,
there is B_D⊆A of size ≤λ such that every row f in the box hits at
least one H_a, a∈B_D, at infinitely many coordinates. The label a can
depend on f. No uniform coordinate containment of D_n in H_a(n) for one
a is required.

Then the desired negative arrow holds. Enumerate the labels into κ.
At each vertex β choose rows by avoiding at coordinate n the first
ℵ_n active labels among those before β, using the existing increasing
schedule. If Y is a κ-sized independent family of vertices, its
coordinate projections give an independent box. All labels in B_D
have bounded indices in κ by regularity, so choose β∈Y later than
that bound. Its row eventually avoids each label in B_D, contradicting
the infinitely-often hit promised for that row. Least-adjacency coloring
preserves triangle-freeness. Row injectivity is not needed.

## Relation to existing methods

The earlier Rado club-envelope criterion gives rowwise cover with
B_D a singleton: one envelope contains D_n at infinitely many n.
Its avoidance follows from the earlier Rado chromatic lower bound.
Thus the new framework accepts all those inputs, but also allows a
different graph or a small collection of envelopes that jointly covers
the box row by row. The cardinal ≤λ on B_D is essential in the present
proof: it is used only for the strict ordinal bound in κ. We have not
proved the existence of suitable H_a in a new ZFC regime.

A collection of ≤λ envelopes can often be merged into one envelope
modulo finite coordinates by the earlier chromatic diagonal construction.
However doing this simultaneously for every B_D could require κ^λ
many envelopes, not κ. Thus the fixed-family rowwise condition avoids
that expansion; whether its existential form is genuinely weaker or
easier to realize remains a research question. Do not claim separation.

## Direct next target

Try to build κ many envelopes satisfying avoidance and rowwise cover in
the strong-limit/SCH-failure and non-strong-limit/small-continuum residual
cases. It suffices to control each independent box by a bounded-index
subfamily; there is no requirement to find a single cofinal envelope.
Neither a local high chromatic graph nor the previously verified
localization criteria alone produce this family.

References: Garti–Hayut–Shelah, [On a problem of Erdős and Hajnal](https://arxiv.org/abs/2502.16625),
Theorem 0.1 and §2; RadoReduction.lean, RadoClubDomination.lean and
research/WEAKER-HYPOTHESES.md. Earlier scheduling is reused rather than
claimed as new. Independent statement plus three definition targets;
no new dependencies, local execution or upstream submission.
