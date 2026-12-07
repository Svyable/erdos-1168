# Variable successor depths: exact one-step reduction and an unbounded-gap obstruction

Status: new Lean candidate for the one-step equivalences; paper argument for the
diagonal obstruction below. Not an asserted solution of Erdős 1168 or a
claim of mathematical priority.

## 1. Exact one-step reduction

Let I be an arbitrary index type, L a filter on I, μ_i infinite cardinals,
and d:I→ℕ a finite depth at each coordinate, not necessarily uniformly bounded.
Let X_d(i) be the initial ordinal of the d(i)-fold successor of μ_i.
Define d^-(i)=max(d(i)-1,0). A top-layer bound g is interpreted via
B_g(i)=X_d(i) if d(i)=0 and B_g(i)=[0,g(i)) otherwise. Write D_step(d,κ)
for a family of ≤κ such bounds eventually capturing each row, and B_step(d,κ)
for every <κ family of rows admitting one common such bound (the large set
can depend on the row). Use the same notation Lc(d,κ) for the localization
cover threshold and Blc(d,κ) for its bounding dual.

For infinite κ:

    Lc(d,κ) iff Lc(d^-,κ) and D_step(d,κ).

For every κ:

    Blc(d,κ) iff Blc(d^-,κ) and B_step(d,κ).

Necessity: inject the preceding alphabet into the current one and restrict
slaloms. On nonzero-depth coordinates, successor regularity makes each
width-μ_i set bounded strictly below the alphabet. At depth zero use the
entire alphabet, so no spurious domination condition is imposed.

Sufficiency: the cap of a top-layer bound has cardinality at most the
preceding alphabet at every coordinate. Encode the captured part into
that alphabet; use a filler elsewhere. Localize the encoded row, then
pull back. Intersect the two filter-large sets. Covering families compose
by a product of two cardinalities ≤κ, still ≤κ. Bounding composes a
single common cap with one common slalom and needs no infinitude of κ.
This is exactly the finite-filter proof generalized to variable depth.

If d is uniformly bounded by D, iterate the one-step equivalence D
times, ending at the full-width alphabet. This gives an exact finite
list of top-down active-layer conditions. The present Lean profile
formalizes the one-step statement, not the iterated bounded-depth corollary.

## 2. Failure of the naive unbounded-depth extension (paper proof)

Use I=ℕ, the cofinite filter, μ_n=ℵ₀, d(n)=n+1 and κ=ℵ_ω.
For every fixed finite j, the truncated depth min(j,d(n)) is eventually
constant j. At fixed j≥1 the countable product of the regular cardinal
ℵ_j has a dominating family of size ≤ℵ_j: every row has bounded range
in ℵ_j, so a constant strictly larger ordinal suffices. For the
intermediate layers k≤j, the same holds with ℵ_k. The verified
finite-successor covering criterion therefore gives a countable-width
slalom family of size ≤ℵ_j≤κ for each truncated product. The j=0
truncation has one full-width slalom. Changing finitely many coordinates
does not affect eventual capture: pad arbitrary values/sets there.

Yet the full product X(n)=ℵ_{n+1} has no countable-width slalom
cover of size ≤ℵ_ω. Suppose S_α (α<ℵ_ω) enumerates such a family
(with repetitions if needed; an empty family cannot cover). At n choose

    f(n) ∈ ℵ_{n+1} \ ⋃_{α<ℵ_n} S_α(n).

The union has cardinality at most ℵ_n·ℵ₀=ℵ_n, strictly smaller
than the alphabet. Every α<ℵ_ω is below ℵ_n for all sufficiently
large n. Thus f eventually avoids each S_α, contradicting eventual
coverage (indeed it is captured by none even infinitely often).

Consequently, bounded-depth truncation cover numbers being ≤κ
for all finite j does NOT imply full variable-depth cover number ≤κ.
This is a ZFC diagonal example, independent of SCH or any PCF theorem.
It does not refute a criterion involving the full moving top-down
layers, nor establish the exact full covering number. In particular,
a countable supremum of the finite truncation numbers cannot
automatically replace the finite maximum in the earlier theorem.

The bounding side in this example behaves differently: every countable
row family is captured pointwise by its coordinate ranges, and the
ℵ₁ many constant ordinal rows α<ℵ₁ cannot all be captured by one
slalom (the union over n of countable slaloms is countable). Thus its
bounding number is ℵ₁. These are paper arguments, not included in
the Comparator targets of this PR.

## 3. Verification and provenance

The exact one-step statements have independent Mathlib-only Challenge,
nine definition targets, named axiom audit and Comparator replay.
The previously verified filter result is
https://github.com/Svyable/erdos-1168/actions/runs/47744263121 .
The present candidate needs its own exact-head CI.

Background: [Slalom numbers](https://arxiv.org/abs/2406.19901),
[Cichoń's diagram and localisation cardinals](https://doi.org/10.1007/S00153-020-00746-3),
and [Separating many localisation cardinals on the generalised Baire space](https://doi.org/10.1017/jsl.2023.21).
These concern related relational invariants and variable widths; no
exhaustive priority review of mixed-cardinal successor-depth products
has been conducted. The diagonal argument is elementary, not asserted
to be new in the literature. No registry or upstream submission.
