# Gapped localization and a candidate strong-cardinal consistency improvement

2026-12-06. Paper-level theorem and relative-consistency derivation.
The combinatorial proof is elementary. Its application to a forcing model
uses the published preprint's Appendix Lemma 4.10 as an external theorem,
not a Lean formalization of forcing. No priority claim or resolution in ZFC.

## Statement

Let λ be strong limit of cofinality ω. Suppose there is an increasing
sequence μ_n of infinite cardinals cofinal in λ, with
μ_n^{+3}<μ_(n+1), and with GCH at μ_n and μ_n^{++}:
  2^{μ_n}=μ_n^+,  2^{μ_n^{++}}=μ_n^{+3}.
For each j=1,2,3 suppose ∏_n μ_n^{+j}, ordered by eventual strict
domination, has a dominating family of size ≤λ^+.

Then λ^+ ↛ (λ^+,(3)_ω)^2.

The GCH assumptions can be replaced by 2^{μ_n}<θ_n and
2^{θ_n}≤μ_n^{+3} for θ_n=μ_n^{++}. More generally use any
finite successor gap with the corresponding domination bounds.

## Proof

1. Finite descent of localization. For infinite κ and infinite μ_n,
   a width-μ_n slalom cover of ∏ μ_n^{+d} of size ≤κ exists iff
   every intermediate successor product ∏ μ_n^{+j}, 1≤j≤d,
   has an eventual dominating family of size ≤κ.
   Necessity: restrict the cover to the smaller alphabets and bound
   each small coordinate set in the corresponding regular successor.
   Sufficiency: induct on d. At d=0 the single full slalom suffices.
   For the top successor, a dominating family captures every row
   eventually in initial segments of cardinality ≤μ_n^{+(d-1)}.
   For each family member choose injections of these segments into
   the smaller alphabet; pull back the inductively given narrow
   slalom cover. The composed cover has size ≤κ·κ=κ.
   This is the separate, independently meaningful ZFC theorem
   in FiniteLocalization.lean (CI pending at time of this note).

2. Put θ_n=μ_n^{++}, b_n=2^{θ_n}=μ_n^{+3}. The previous step gives a
   width-μ_n slalom cover of ∏ b_n of size ≤λ^+.

3. Use the classical shift graph on X_n={(a,b):a<b<θ_n}.
   It is triangle-free: a positive triangle of distinct increasing
   arcs would, after ordering their starting points, force the
   terminal point of the first arc to equal both later starting
   points, which are distinct. By the incoming-color-set argument
   its chromatic number is >μ_n because θ_n>2^{μ_n}.
   Every μ_n-colorable induced subset lies in Cross(P) for a
   partition P of θ_n into ≤2^{μ_n} pieces. Conversely Cross(P)
   is μ_n-colorable by the distinguishing-bit coloring.
   There are at most 2^{θ_n} such partitions (code as subsets of
   θ_n×μ_n), and the common refinement of ≤μ_n such partitions
   still has at most 2^{μ_n} pieces.

4. Enumerate the local partition bases using the alphabets b_n.
   For each slalom take at each coordinate the common refinement
   of its listed partitions (empty slalom entries may use the
   trivial partition). The resulting sequences of chromatic-small
   sets form a cofinal family for eventual inclusion in the
   product of the chromatic ideals. This proves the needed upper
   bound; the independent-cut lower-bound construction is NOT
   needed for this implication.

5. The μ_n increase cofinally in λ. For ≤λ many sequences of
   chromatic-small sets, enumerate them in λ slots and at level n
   take the union of the first μ_n slots. That union is μ_n-colorable
   (μ_n·μ_n=μ_n), so misses a point of X_n. Choose that point.
   The resulting row eventually avoids each individual sequence.
   This also works if some sequences are repeated. Consequently,
   enumerate the cofinal base from step 4 in λ^+ slots. At stage
   α<λ^+ avoid all base sequences with index ≤α AND the previously
   chosen rows (view each as a singleton-set sequence). There are
   ≤λ constraints, so the diagonal argument supplies a fresh row.
   Every eventual chromatic-small box meets the resulting family
   L in fewer than λ^+ rows.

6. Color distinct rows by n+1 if their first difference occurs at n
   and their X_n values are adjacent in the shift graph; otherwise 0.
   A positive monochromatic triangle would project to a triangle
   of distinct vertices in X_n. If A⊆L is zero-homogeneous, then at
   every prefix of length n the set of its realized immediate
   successors is independent. There are at most μ_n possible prefixes:
   each earlier θ_i<μ_n and finite products preserve the largest
   infinite cardinal (at n=0 there is just the empty prefix).
   Hence the entire projection of A to X_n is μ_n-colorable.
   A lies in a chromatic-small box, so |A|<λ^+.
   Transport the coloring along an enumeration of L.

This proves the stated conditional ZFC theorem.

## Application to SCH failure: what the cited forcing theorem gives

Garti–Hayut–Shelah, [arXiv:2502.16625v2](https://arxiv.org/abs/2502.16625v2),
Appendix pp. 23–28 (PDF pp. 22–27), define the interleaved-collapse
extender-based Prikry forcing from a (κ,κ^{++})-extender E, with a
ground-model regular-cardinal-valued h(α)>α^{++}. On printed p.24
they list the properties: cf κ=ω, 2^κ≥κ^{++}, preservation of all
cardinals outside the intervals (h(ρ_n),ρ_(n+1)) and (h(ω),ρ_0),
and GCH below κ if the ground model satisfies GCH.

Take h(α)=α^{+5} on the relevant infinite cardinals (arbitrary valid
values on other arguments). Begin with GCH, as required in the appendix.
With the stated collapse pattern, κ becomes aleph_omega, is strong
limit, and the preserved sequence satisfies ρ_n^{+5}<ρ_(n+1).
All finite successors through +5 are preserved and regular.
Lemma 4.10 on printed p.28 says that for ground-model g(α)
regular, g(α)>α^{++} on a measure-one set and g(ρ_n) regular in
the extension (≤h(ρ_n)), the product has tcf κ^+.
Apply separately to g_j(α)=α^{+(j+2)}, j=1,2,3.
Set λ=κ and μ_n=ρ_n^{++}. The hypotheses above now hold, and
2^λ≥λ^{++}. The negative relation follows.

Thus, SUBJECT TO validation of the exact hypotheses and correctness
of the cited forcing results, this is a relative-consistency derivation
at aleph_omega from the extender/strong-cardinal input of the appendix,
without the supercompact preparatory iteration of Section 2. In
particular a strong cardinal with the required GCH setting is a
sufficient starting hypothesis; do not assert optimal consistency
strength, or equivalence to o(κ)=κ^{++}. The latter is not proved here.

There is no contradiction with the gapless obstruction. The parameters
here are μ_n=ρ_n^{++}, b_n=ρ_n^{+5}; μ_(n+1)>b_n. The intervening
regulars need not have small product cofinality. Indeed the high PCF
cofinality must reside outside these finite successor windows.

## Novelty and audit gates

- The consistency conclusion at aleph_omega is known from a
  supercompact in GHS Section 2. Their strong-cardinal Theorem 1.3
  is at aleph_(omega^2); Question 2.9 asks about consistency strength
  at aleph_omega. The possible improvement here is the combination
  of elementary localization descent and explicit shift-graph ideals
  with their own Appendix Lemma 4.10. It is NOT a new forcing theorem.
- Shift graph chromatic bounds are classical (Erdős–Hajnal, 1968).
  Ideal lifting and diagonal construction are already in Shelah
  Sh:620, https://arxiv.org/abs/math/9804156. Cite both.
- Reviewed the v2 appendix and Section 2. Targeted searches did not
  find this exact synthesis. No exhaustive review or specialist
  confirmation; in particular compare the detailed arguments of
  Gitik/Hayut and the full Sh:620 prior art.
- Independently verify the cardinal-preservation and tcf hypotheses
  of Lemma 4.10 in the same generic extension, and check whether
  the stronger assumptions used in the paper's preparatory forcing
  are actually necessary for the appendix. Seek expert criticism
  before any public claim of improved consistency strength.
- Formalize and compare the finite-successor criterion, the explicit
  shift graph and local partition base, and the ZFC implication of
  the three dominating families. The external forcing result must
  be clearly separated from every kernel-verified declaration.
- No upstream category change or registry ID until the exact statement
  is verified and the registry process is complete.

## Independent cross-check: use the authors' own local ideals

The shift graph is not essential for the consistency derivation.
Apply GHS Claim 2.1 directly at the regular cardinals
χ_n=ρ_n^{+3}, θ_n=ρ_n^{+4}. GCH below λ ensures
θ_n^{<χ_n}=θ_n: since χ_n=ρ_n^{+3} is regular and 2^χ_n=θ_n,
(2^χ_n)^δ=2^χ_n for 0<δ<χ_n. The dual ideal I_n is
χ_n-complete (closed under ≤ρ_n^{++} unions), proper, and contains
all singletons and all zero-homogeneous sets of the local triangle-free
coloring. Enumerate I_n by at most 2^θ_n=ρ_n^{+5} codes.
A width-ρ_n^{++} slalom cover of the code product produces a small
cofinal family of ideal sequences by taking the unions of the listed
sets. The same diagonal argument builds λ^+ rows eventually avoiding
every sequence of null sets, after a bounded initial set of rows.
This is precisely the tail property (C)(ג) in GHS Theorem 2.2.
Apply the first-difference proof with its indexing correction:
evaluate the local coloring at the first differing coordinate itself,
and keep the cardinal λ^+ (not λ) in the final size bounds.

Thus the application needs only the finite-successor localization
lemma plus the authors' Claims 2.1, 2.2 (corrected), and 4.10 and
their appendix's forcing properties. It does not need the novel
exact local partition-cofinality identity, independent cuts, or a
new forcing iteration. This simpler derivation should be preferred
for independent expert audit. It strengthens confidence in the
candidate but is still not an independently verified forcing result.

## Registry gate

The finite-successor criterion has its own Mathlib-only declarations
in Challenge.lean and is now selected in comparator.json. The local
coloring/ideal and forcing implications are not represented as
checked targets. Do not submit this snapshot until the independent
comparison and Palomar's own full preflight both pass, the metadata
is aligned, and proof provenance is checked.
