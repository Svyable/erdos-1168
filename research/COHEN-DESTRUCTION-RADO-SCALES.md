# Cohen destruction of cofinal-first-coordinate Erdős–Rado witnesses

2026-12-06. AI-assisted research. This is a paper proof of a preservation
obstruction, not a positive partition relation and not a resolution of
Erdős 1168. Novelty has not been established. The Lean module formalizes
only the two stated combinatorial ingredients.

Write λ=ℵ_ω, κ=λ⁺. Let (θ_n:n<ω) be a strictly increasing
cofinal sequence of uncountable regular cardinals below λ, chosen
with θ_n>ℵ_n. On θ_n³ use the classical Erdős–Rado triple graph:
p→q iff p₀<q₀ and p₁<q₀<p₂<q₁; adjacency is its symmetrization.
See [Erdős–Rado (1960)](https://www.renyi.hu/~p_erdos/1960-01.pdf)
and the already formalized RadoReduction.lean. Use the least-adjacency
countable coloring of a family of rows indexed by κ.

## 1. Independent interval boxes

For any C⊆θ put
    I(C) = {(a,b,c): a<b<c, c∈C, C∩(a,b]=∅}.
Then I(C) is independent. If p→q within I(C), p₂∈C and
q₀<p₂<q₁, a contradiction. Symmetrization does not matter.
C need not be a club for this conclusion.

This is stronger than merely putting a row into the μ-colorable
club envelope of PR #25. Membership in I(C) provides actual
independence without any subsequent product of color palettes.

The corresponding Lean candidate is
Erdos1168.CohenDestruction.intervalIndependent_independent.

## 2. A local forcing extension

Let θ be uncountable regular. Present Add(θ,1) as partial binary
functions on θ×θ of size <θ, using a fixed ground-model bijection.
For the generic bits define f(x)=min{y:g(x,y)=1}; the existence of
a 1 in every row is dense. Define the club
    C_f={δ<θ : ∀ x<δ, f(x)<δ}.
This set is closed, and unbounded by regularity of θ in the
extension (iterate suprema countably many times).

Let p be a condition and suppose a<b<c<θ, with a strictly above
both projections of dom(p). Then p has an extension forcing
(a,b,c)∈I(C_f).

Indeed, set the bits (a,y) to 0 for y<b and (a,b) to 1.
For each x<c with x≠a set the bit (x,a) to 1. These instructions
are mutually consistent and do not conflict with p: p touches
neither row a nor column a, and all prescribed bits are distinct
except harmless repeats. Their number is <θ. Thus f(a)=b, and
f(x)≤a<c for all other x<c. So c∈C_f, whereas for a<δ≤b,
f(a)=b≥δ excludes δ from C_f. This works for arbitrary c>b,
including successor ordinals; the club may contain successors.

All extensions here use ground ordinals and ground-defined
sets. In particular, if the original p belongs to a ground
model, the displayed extension also belongs to that model
even when the parameters were chosen in an outer model.

## 3. Main destruction theorem

**Theorem (paper).** Let V be a model of ZFC, let θ_n be as above
and suppose Q=∏_{n<ω} Add(θ_n,1)^V with full support preserves
κ regular and the θ_n regular cardinals. Let r_α=(a_α,b_α,c_α)
for α<κ be a V-family of rows, with increasing triples eventually.
Assume the following tail-cofinality condition:

    for every g∈∏θ_n and every β<κ there are α≥β and N<ω
    such that a_α(n)>g(n) and a_α(n)<b_α(n)<c_α(n)
    whenever n≥N.

Then in V^Q, the least-adjacency coloring on these rows has a
zero-homogeneous subset of size κ.

The statement also holds for rows belonging to an intermediate
model M, with Q the *ground* product computed in V, provided M
has no new countable ordinal sequences over V, the family is
tail-cofinal in M, and Q preserves the indicated regularities
over M. This version is used below.

*Proof.* For each n let C_n be the club obtained in §2 from the
nth generic column. Work in the model containing the row family.
Given p∈Q and β<κ, form g∈∏θ_n strictly above or equal to
the supremum of the two projections of dom(p_n); regularity in
V gives such a bound below θ_n. Tail-cofinality gives α≥β
and N with a_α(n)>g(n) and increasing triples for n≥N.

Apply §2 independently to every coordinate n≥N, and retain
p_n at the finitely many remaining coordinates. Full support
makes the resulting tuple q a condition below p, forcing
r_α(n)∈I(C_n) for every n≥N. In the intermediate-model version,
q is a ground condition: the countable sequence of row ordinals
is ground, p is ground, and the extension rule is ground-definable.
There is no hidden appeal to the full Cohen poset as recomputed
in M.

For every β<κ, the conditions witnessing such an α≥β are dense.
Hence the set of α whose rows eventually belong to the independent
boxes has size κ by regularity of κ in the final extension.

Pigeonhole first on the integer N at which membership starts.
There is a κ-sized subfamily with a common N. Next pigeonhole
on its finite prefix of triples below N: the number of choices
is <κ (a finite product of cardinals <κ). There is a κ-sized
subfamily with identical prefixes. At each coordinate below N
the local values are identical, so there is no edge. At every
coordinate at or above N they belong to I(C_n), so there is no
edge there either. The least-adjacency color on every pair in
the subfamily is zero. ∎

The pure combinatorial finite-exception recovery is the Lean
candidate Erdos1168.CohenDestruction.full_independent_of_eventual.
The forcing statements are paper arguments only.

## 4. This really destroys some negative-arrow witnesses

In a GCH ground model construct a cofinal sequence of first
coordinates as follows. The product ∏θ_n has size κ:
its upper bound is λ^ω≤2^λ=κ and the diagonal argument
below gives the lower bound. Enumerate all its functions
as (g_α:α<κ), allowing repetitions.

At the same time enumerate all sequences of local independent
sets (there are at most ∏2^{θ_n}≤2^λ=κ). For row α and coordinate n,
activate at most ℵ_n earlier sequences using the existing
RadoReduction scheduling construction. Choose an increasing
triple with first coordinate >g_α(n) outside their union.

Such a triple exists: the induced graph on increasing triples
above any fixed bound has chromatic number θ_n. The cofinal-fiber
proof from RadoReduction works unchanged on this tail (and
can extend any coloring of increasing triples to the remaining
triples with an arbitrary default color, since all triples
constructed in the proof are increasing). The active union has
chromatic number at most ℵ_n<θ_n.

The standard scheduling proof gives a genuine witness to
κ↛(κ,(3)_ω)² in V. To ensure tail-cofinality, one can either
repeat each g on an unbounded set of indices (partition κ into
κ sets of size κ), or replace g_α by an eventual strict bound
for all functions enumerated by index α, as follows.

Every family of ≤λ functions in ∏θ_n has an eventual strict
upper bound: enumerate the family in λ slots; at n take an
upper bound strictly above the values of the first ℵ_n slots.
There are <θ_n such values, so the upper bound exists.
Each slot is active at every sufficiently large n. This also
proves that the product has no cofinal family of size ≤λ.
Thus a family of size κ dominating the whole product is
automatically tail-cofinal, provided the increasing-triple
condition holds eventually on every row.

Force with the full-support Q from §3. Under GCH this forcing
preserves all θ_n and κ: for each n the finite prefix is
θ_n⁺-cc by the usual generalized Δ-system argument, the
remaining tail is θ_{n+1}-closed, and Easton's lemma gives
preservation of θ_n and rules out a cofinal sequence in κ of
length θ_n. Hence cf κ in the extension is ≥λ, and since λ
remains singular of cofinality ω and cofinalities are regular,
cf κ>λ; consequently κ stays regular. Countable closure
preserves reals and countable ordinal sequences. The same
argument applies when the θ_n are a subsequence of the finite
alephs (use finite prefixes to check each finite aleph).
The forcing has size κ in V and so preserves cardinals above κ.

Theorem §3 destroys the specific ground witness. It does not
destroy the negative partition relation: in this small product
extension 2^λ=κ by the standard finite-prefix nice-name count
and countable closure, so EHR still gives a witness, potentially
a different one. Thus failure of ground-witness preservation
is not merely a hypothetical consequence of failure of Knaster.

The cardinal-preservation and arithmetic statements are standard
forcing arguments, not Lean-certified. The main destruction
theorem states preservation explicitly so it does not depend on
these ancillary calculations.

## 5. Application to the constant large Cohen-product test model

Use the model from PR #20:
    P=∏_{1≤n<ω} Add(ℵ_n,Θ), full support, Θ=κ⁺,
over GCH, with the cardinal-preservation and Θ-cc facts M0.
Fix a family of κ Rado rows on a cofinal subsequence θ_n
of the finite alephs. Suppose it has increasing triples eventually
and satisfies tail-cofinality in the final extension.

A name for the row family can be coded by a subset of κ
(the family is κ many countable sequences of ordinals <λ).
By Θ-cc a nice name for this code uses at most κ conditions,
each of total support size ≤λ. Thus the family uses at most κ
Cohen columns at each level. Choose a fresh column at each
θ_n outside these supports. Factor the ground full-support
product as the product of the selected single-column factors
Q and the complement. Let M be the complementary extension.
The row family belongs to M; M has no new countable ordinal
sequences, since the complementary product is countably
closed. The generic for Q is generic over M by product
factorization. Q is the ground poset, not the poset
recomputed in M.

Tail-cofinality is downward absolute to M for this family:
each relevant product function is ground by countable closure,
and the quantified witness consists of ordinal α and integer
N, with the relation between the fixed rows and g absolute.
The final model preserves the required regularities by M0.
Apply the intermediate-model version of §3.

**Consequence:** in the constant large Cohen-product test model,
no least-adjacency Rado row coloring with a tail-cofinal first
projection can witness Erdős 1168, even if the row family is new
in the extension. In particular simply taking a PCF scale as
the first coordinate and augmenting it with two larger
coordinates cannot settle that model.

The conclusion does NOT exclude all Rado row families. A
non-cofinal first projection can be unbounded in eventual
domination, and the present proof supplies no way of forcing
a box to capture κ of such rows. It also does not exclude
other graph constructions or prove the positive relation.

## 6. Next concrete target

For arbitrary Rado witnesses, the first-coordinate projection
cannot have a κ-sized eventually bounded subfamily in the
club-envelope avoidance construction: a club above that bound
would contain every such row in its envelope eventually.
But boundedness and cofinality are distinct. The obstruction
above excludes the cofinal extreme for actual independent
boxes; a direct attack must distinguish the intermediate
unbounded but non-cofinal case, or abandon these graph rows.

Investigate a reduction of such unbounded families to cofinal
ones on a restricted infinite set of coordinates, with control
of independence at the remaining coordinates. A cofinal scale
alone is not such a reduction. Also investigate other
triangle-free graphs with independent sets admitting a more
flexible local Cohen capture construction.

Sources: [Garti–Hayut–Shelah, On a problem of Erdős and Hajnal]
(https://arxiv.org/abs/2502.16625); the classical Erdős–Rado
graph cited above; PR #20's EASTON-FULL-PRODUCT.md and
IN-EXTENSION-WITNESSES.md; PR #25's RADO-CLUB-DOMINATION.md.
The literature search did not establish priority for this
destruction statement. No registry targets changed.
