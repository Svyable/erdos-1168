# Destroying Rado row witnesses with a tail-cofinal third projection

2026-12-06. AI-assisted paper proof. Extends PR #31 (merged at
014d6eec3485a3e8caf78b43767943d4e91cc03d). No claim of a solution
to Erdős 1168, priority, or a positive partition relation. The
independent-cut and split-box recovery statements have separate Lean
candidates; the scale and forcing arguments remain paper-only.

Write λ=ℵ_ω, κ=λ⁺. Let θ_n be increasing uncountable regular
cardinals cofinal in λ, and assume κ>(2^ℵ₀)⁺. For rows
r_α(n)=(a_α(n),b_α(n),c_α(n)) in θ_n³, use the classical
Erdős–Rado adjacency p→q iff p₀<q₀ and p₁<q₀<p₂<q₁,
symmetrized. The least-adjacency coloring has color zero iff
there is no adjacency at any coordinate.

## 1. Robustification of the scale splitting

Assume a strictly eventually increasing cofinal scale
(f_ξ:ξ<κ) in ∏θ_n. Write u<*v for eventual strict inequality.

For any finite tuple of product-function families (u^i_α:α<κ),
there is a κ-sized subfamily, one scale function h, and sets
I_i⊆ω such that:

* each selected u^i_α is eventually ≤h off I_i and eventually
  >h on I_i;
* for every g∈∏θ_n, fewer than κ selected indices fail
  g<*u^i_α on I_i.

This strengthens the earlier conclusion of mere tail cofinality.
There is no need to assume any projection is unbounded; a
corresponding I_i may be empty. The second assertion is vacuous
when I_i is finite.

Proof: Take the stationary set of δ<κ of cofinality
ρ=(2^ℵ₀)⁺. At each δ use the row indexed δ, and form the
finite tuple of crossing classes
    ([{n:u^i_δ(n)>f_ξ(n)}]_Fin)_i,   ξ<δ.
These tuples are nonincreasing in ξ in the coordinatewise
quotient Boolean algebra, because the scale is eventually
strictly increasing. There are at most 2^ℵ₀ possible tuples,
so one value occurs cofinally in δ and monotonicity makes the
tuple constant on a tail [ξ_δ,δ). Press down ξ_δ by Fodor,
obtaining stationary many δ and a single ξ*. Pigeonhole the
constant tuple over <κ possibilities, retaining a set S
of size κ, and fix representatives I_i of its classes. Set
h=f_ξ*. The first assertion follows by evaluating at ξ*.
For any g, choose ξ≥ξ* with g<*f_ξ. Every δ∈S above ξ
satisfies g<*u^i_δ on I_i by stabilization at ξ. There are
fewer than κ δ≤ξ. This is the strengthened second assertion.
All conclusions survive arbitrary κ-sized thinning. ∎

If all rows are eventually increasing triples, the classes
[I_a]⊆[I_b]⊆[I_c] are nested, and representatives may
be adjusted by finite sets so that I_a⊆I_b⊆I_c literally.

## 2. The third-coordinate theorem

**Theorem (paper).** In the setting of PR #31, assume a
<*-increasing cofinal κ-scale in ∏θ_n and replace first-coordinate
tail cofinality with third-coordinate tail cofinality:

    for every g∈∏θ_n and β<κ, some α≥β satisfies
    g<*c_α and a_α< b_α< c_α eventually.

Then the ground full-support product Q=∏ Add(θ_n,1) destroys
the specified least-adjacency row coloring, assuming the stated
cardinal regularities are preserved. The result also holds in
the intermediate-model formulation of PR #31 when there are
no new countable ordinal sequences over the ground of Q.

Proof. First thin using the scale: recursively choose distinct
increasing indices α_ξ with f_ξ<*c_{α_ξ} and eventual increasing
triples. For each g, all but fewer than κ selected indices
satisfy g<*c. Relabel the family by ξ. Consequently any
κ-sized subfamily has the same robust third-coordinate property.

Apply §1 to the three projections. Since the third projection
remains robustly cofinal on the whole product, I_c must be
cofinite: if its complement were infinite, all selected
c would be eventually ≤h there, contradicting that all but
<κ exceed h eventually everywhere. Take I_c=ω. We have
literal I=I_a⊆J=I_b, the common h, and κ selected rows.

For every n∈J\I define
    D_n={(a,b,c): a≤h(n)<b}.
For every n∉J define
    D_n={(a,b,c): b≤h(n)<c}.
These are independent sets: in the first region p₁<q₀ is
impossible, in the second p₂<q₁ is impossible. Every selected
row eventually belongs to D_n on the two respective regions,
by evaluating the crossing classes at ξ* and the robustness
of the third projection. In fact the scale-splitting argument
already guarantees eventual >h on I_c for each selected row.

For n∈I take D_n=I(C_n) from the fresh generic club construction
of PR #31 §2. Given any condition p and any bound β on the
relabeled indices, take g(n) above the two projections of
dom(p_n) where n∈I (else any value). By §1 all but <κ of
the selected rows eventually have a(n)>g(n) on I. Choose
one with index ≥β. Extend p simultaneously at all sufficiently
large n∈I by the local construction in PR #31 §2, preserving
the remaining coordinates. This forces eventual membership
in D_n on the whole of ω. Full support and absence of new
countable ordinal sequences ensure that the extension is a
condition of the ground poset, as in the earlier proof.

Density for every β gives κ many captured rows in the extension.
Pigeonhole on the finite exception length and the finite prefix.
All pairs in the resulting κ-sized family are nonadjacent at
every coordinate. ∎

If I is finite, the same conclusion already holds without
forcing: finite-prefix recovery from the fixed cuts suffices.

## 3. More general robust third projections and bounded remainder

The initial tail-cofinal assumption is only one way to guarantee
that the third crossing class is cofinite. It is sufficient that
on every infinite K⊆ω, every g∈∏θ_n eventually bounds fewer
than κ of the third projections on K. Apply §1 and note that
an infinite complement of I_c would contradict this hypothesis.
This version can be used for arbitrary, not necessarily monotone,
third projections.

If the third crossing class has infinite complement, the same
proof handles all three nonzero regions I_a, I_b\I_a,
I_c\I_b. The remaining coordinates have all three entries
eventually ≤h(n). If their induced graphs on these bounded
initial segments admit a uniformly bounded palette μ with
μ^ℵ₀<κ, these coordinates can also be eliminated. For each row,
record its palette labels there, choosing arbitrary defaults
at its finitely many exceptional positions. There are <κ
possible signatures. Thin to one signature, then one finite
exception length. The new family still has robust cofinality
on I_a by §1, so perform the density argument there with the
additional fixed independent color classes on the complement.
Finite-prefix recovery completes the proof. In particular
it suffices that the bounded initial segments have uniformly
bounded cardinality below λ when 2^ℵ₀<λ.

The case of unbounded cardinalities of the bounded initial
segments remains open. One cannot iterate countable many
thinnings and assume their intersection still has size κ,
nor sum countably many finite exception sets and treat the
result as finite. The robust conclusion of §1 makes any
finite number of further thinnings legitimate, but does not
supply an infinite-depth argument.

## 4. Application to the large Cohen test model

For the constant large full-support Cohen product of PR #20,
the ground GCH scale exists by the diagonal construction
of PR #31 §4, and remains cofinal because no countable
ordinal sequences are added. Given any κ-indexed row family
in the final model, the κ⁺-cc support argument of PR #31 §5
allows a fresh column at each θ_n outside the name of the
family. The complementary intermediate model contains the
rows and the scale, and the third-coordinate tail-cofinal
condition is absolute between it and the final extension.
Apply §2 over that intermediate model to the fresh product.
Consequently even new row families with third-coordinate
tail cofinality cannot witness 1168 in this test model,
conditional on the cardinal-preservation/name-support facts
used previously.

This rules out a strictly broader sufficient pattern for
destruction than first-coordinate cofinality: third
cofinality allows the first coordinates to be bounded,
even constant. It does not assert existence of a ground
negative-arrow witness with third but not first cofinality;
for instance bounded first coordinates alone may make the
graph trivial. Arbitrary Rado row witnesses and the original
unconditional problem remain open.

## 5. Lean and sources

Erdos1218/CohenDestruction.lean adds the definitions firstCut,
secondCut, splitBox and the theorems firstCut_independent,
secondCut_independent, splitBox_independent and
full_independent_of_split. The latter uses the previously
verified finite-prefix recovery theorem. Named axiom audits
are included; fresh CI is required for the new revision.

Prior art: [Erdős–Rado (1960)](https://www.renyi.hu/~p_erdos/1960-01.pdf),
[Garti–Hayut–Shelah](https://arxiv.org/abs/2502.16625), and
the repo's [PR #31 proof](COHEN-DESTRUCTION-RADO-SCALES.md).
The stabilization and Fodor argument is elementary. No
claim of originality or comprehensive literature review.
