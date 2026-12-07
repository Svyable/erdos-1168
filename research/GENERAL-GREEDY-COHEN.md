# A general greedy Cohen obstruction to chromatic envelopes

2026-12-07. AI-assisted paper argument and candidate Lean combinatorics.
Not a positive partition relation, no unconditional solution, no priority
claim. Forcing preservation is an explicit external hypothesis.

## 1. Local extension

Let θ=μ⁺ be regular uncountable, μ infinite. Let G be any irreflexive
symmetric triangle-free graph on θ with χ(G)=θ. Let U be μ-colorable
and P,B have size ≤μ. There is x outside B∪U, nonadjacent to every
vertex of P. Indeed each open neighborhood N(p) is independent;
U∪B∪⋃_{p∈P} N(p) is a union of at most μ independent sets
(use singletons for B). If it covered G, χ(G)≤μ, contradiction.

No special order geometry, definability or local cardinal-power
equality is needed. The graph may be new in an intermediate model.

## 2. Greedy independent set from a Cohen column

Let V⊆M be transitive ZFC models with the same ordinals and with θ
regular in both; let Q=Add(θ,1)^V, the ground poset of binary partial
functions of size <θ. Let G∈M satisfy §1 in M. Work in an extension
by a Q-generic over M, assuming θ remains regular there.

From the generic total bits b:θ→2, define I by well-founded recursion:
include vertex x iff b(x)=1 and x is nonadjacent to all previously
included vertices. This is an independent set for G. Decisions
below t depend only on bits below t.

For each U∈M of chromatic number ≤μ in M, and every ground condition
p∈Q, take t<θ strictly above all of dom(p). Fill all undecided bits
below t by zero. This prefix is a ground set and determines the
already selected vertices P⊆t in M. Apply §1 with B=t and U to find
x≥t outside U and nonadjacent to P. Extend p by the filled prefix,
zeros on [t,x), and bit 1 at x. This is a ground condition: its
definition uses only p and the ordinals t,x, not a new set from M.
It forces x∈I\U, by prefix stability and the zero gap.

Thus, for every such envelope U, conditions forcing I⊄U are dense
in the *ground* poset over M. One generic independent set escapes
all envelopes from M. The proof works for any ground poset containing
the indicated bounded zero-fill extensions, not just Cohen.

This differs from the Rado club argument in RADO-CLUB-DOMINATION.md:
we do not need an exact formula for the cofinality of the chromatic
ideal or a special family of independent sets. The explicit greedy
algorithm deals with graphs in M even when Q has not been recomputed
there. Neither the size nor the closure of Add(θ,1)^M is assumed.

## 3. Consequence in the large Cohen-product test model

Use the external assumptions M0 from PR #20, as in
COHEN-DESTRUCTION-RADO-SCALES.md: start with GCH, λ=ℵω, κ=λ⁺,
Θ=κ⁺, force with the full-support ground product
∏_{1≤n<ω} Add(ℵ_n,Θ). Assume cardinal preservation, Θ-cc,
and support count ≤λ per condition. These are not reproved here.

Let θ_n=μ_n⁺<λ be a strictly increasing sequence of regular
successors (thin or reindex as needed), G_n arbitrary triangle-free
graphs on θ_n of chromatic number θ_n in the final extension.
Suppose there are ≤κ envelopes U(β,n), each μ_n-colorable.

Code the graphs, envelopes and proper local colorings of the envelopes
as a single relation of size ≤κ. By Θ-cc and the support count,
its name uses ≤κ Cohen columns per block. Pick one fresh column at
each θ_n and factor the ground product into these columns Q and
the complement. Let M be the complementary extension. All the
coded objects belong to M. The graph's chromatic number cannot
decrease from the final model to M; the included proper colorings
certify the upper bounds for the envelopes in M.

In each fresh coordinate the greedy generic from §2 gives an
independent set D_n meeting every allowed set θ_n\U(β,n).
The individual selected column is generic over M (product
factorization). This proves that arbitrary-row selection from
these envelopes cannot be robust: choose a point in D_n\U(β,n)
for every β,n. ALL selected rows are pairwise nonadjacent at
every coordinate.

Unlike PR #54, this conclusion holds for *all* local triangle-free
graphs of full chromatic number, not just Rado triple graphs,
and needs no generalized dominating number calculation. For a
fixed n this proves the independent-test envelope cofinality
is >κ in this model, for every such graph. The trivial upper
bound 2^θ_n=Θ under the stated M0 arithmetic yields equality
with Θ. This remains a conditional paper-level model calculation.

## 4. Stronger: destroy a coordinated row family with tail avoidance

The same mechanism obstructs a standard direct Luzin construction,
not merely robustness under arbitrary selections.

Let r_α∈∏θ_n for α<κ be a family in M. Say it is tail-avoiding if
for every sequence H_n∈M of μ_n-colorable sets and every β<κ,
there are α≥β,N<ω such that r_α(n)∉H_n for n≥N.
A GHS-style eventually-avoiding family for the full chromatic ideal
satisfies this weaker quantifier pattern.

Claim: after the fresh full-support product, κ rows lie in an
independent box, modulo finitely many coordinates, provided the
family is tail-avoiding in M and the countable ordinal sequences
of M are ground. Assume κ regular is preserved.

Proof: given p=(p_n) and β, take a ground cutoff t_n above dom(p_n),
fill missing bits below t_n with zero, and compute the initial
selected set P_n in M. Let
    H_n=t_n ∪ ⋃_{x∈P_n} N_{G_n}(x).
It is μ_n-colorable in M, by the same singleton/neighborhood argument.
Use tail avoidance to find α≥β,N such that x_n=r_α(n) lies outside
H_n on the tail. For n≥N, fill the zero gap [t_n,x_n) and set bit
one at x_n. The resulting q extends p and forces r_α(n)∈D_n for
n≥N. It is a ground full-support condition: the sequence of ordinals
(t_n,x_n) is in V, since M adds no countable ordinal sequences,
and the extension is a ground-definable function of p and those
ordinals. No new subset of a coordinate is needed in the condition.

For every β such q is dense. The set of captured indices is therefore
unbounded in κ, hence of size κ. Thin to one finite cutoff, then to
one finite prefix (the product of finitely many θ_n is <κ).
The remaining κ rows are nonadjacent at every coordinate.

In the large Cohen test model any purported final-model tail-avoiding
κ-family and its local graphs can be included in the name-support
factorization of §3. Tail avoidance descends to M: every sequence
of chromatic-small sets in M is still small in the final model,
and the witness α,N is absolute for fixed rows and sets. The
complementary product is countably closed, so the countable-sequence
hypothesis used above holds. Thus no family satisfying this weak tail-avoidance condition can
also be a witness there. The weak condition by itself is not excluded:
for example a sufficiently rich repeated family may have both many
avoiding rows and many captured rows. The stronger GHS-style condition
that all but fewer than κ rows eventually avoid each small-set sequence
is excluded outright, since the captured κ rows contradict it.

This generalizes the earlier Cohen destruction mechanism from Rado
triple graphs to arbitrary full-chromatic triangle-free graphs. It
is not a logical strengthening of the prior theorem on all Rado
rows with a cofinal first projection; those need not satisfy full
chromatic tail avoidance. It does NOT exclude a family merely
meeting each independent box in <κ points. Such a family
need not be tail-avoiding. Nor does it exclude envelope methods
with nonchromatic local exclusions, alternative edge certificates,
or an original negative-arrow witness.

## 5. A residual necessary condition on every coordinated witness

By the contrapositive of §4, in the stated Cohen test model, every
κ-sized subfamily of a successful full-chromatic local-graph witness
must FAIL weak tail avoidance. Relabel that subfamily by κ. There
are μ_n-colorable envelopes H_n and β<κ such that for every α≥β
the set of coordinates with r_α(n)∈H_n is infinite. Since the
continuum is <κ, thin to κ rows with the same infinite hit set I.
Thus on each n∈I, every retained local value lies in H_n, a graph
of chromatic number ≤μ_n.

This isolates the surviving situation: on some infinite subsequence,
all retained rows occupy a low-chromatic restriction of the original
local graphs. If the chromatic bounds on I are uniformly bounded by
a finite-index aleph ν<λ, then their palette signatures have ≤ν^ω<κ
possibilities (small continuum). One can thin to κ rows independent
simultaneously on I. If I is cofinite, finite-prefix recovery defeats
the witness. If I has infinite complement, it removes I from the
active coordinates; the original witness would have to persist on
the complement.

The unbounded-width case is not eliminated. In particular no
countable iteration of κ-sized thinnings is legitimate without
a separate fusion argument, and a cofinal sequence of μ_n can
have μ_n-product cardinality κ or larger. The residual condition
is a concrete restriction rather than a complete classification.

## 6. Next target and review boundaries

The surviving direct target in the Cohen test model is a κ-family
of rows meeting each independent box in <κ points, without the
strong eventual-avoidance property. A proof by generic diagonal
avoidance of the full local chromatic ideals cannot work there,
even with graphs tailored to the extension. This distinguishes
the strong GHS hypothesis from the weaker exact product-witness
condition; it does not establish separation of the latter from
the original partition problem.

Sources and prior art:
- Garti–Hayut–Shelah, https://arxiv.org/html/2502.16625v2,
  Theorem 2.2 and Claim 2.8 (local filters and their preservation).
- Erdős–Rado, https://www.renyi.hu/~p_erdos/1960-01.pdf
  (classical high-chromatic triangle-free graphs).
- Repository PR #19's universal independent-set diagonal lemma,
  PR #31's ground-poset zero-fill argument, PR #54's robust local
  envelope obstruction. The greedy extension uses their elementary
  ideas. No claim that generic independent-set constructions or
  forcing with partial independent sets are new.
- Exact general forcing application and M0 assumptions remain
  subject to independent review. No extensive specialist priority
  search for the present synthesis is asserted.

Lean: GreedyEnvelope.lean isolates the local extension, independence
of greedy selection, prefix stability, and the zero-gap lemma. CI
and axiom audit required. Forcing and cardinal specialization
remain paper-level; no registry/upstream claim.
