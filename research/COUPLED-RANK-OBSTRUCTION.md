# Coupled PCF ranks: capacity obstruction and an alternative scale-array target

2026-12-07. AI-assisted paper proofs, no priority claim or solution of
Erdős 1168. The abstract prefix assembly lemmas in OmittingChain.lean
are Lean candidates; the cardinal specialization below is a paper
argument. The preceding dense-open rank reduction in PR #46 is now
merged; CI run 47883442709 audited its three new declarations with
the standard axioms only.

Let λ=ℵω be strong limit and κ=λ⁺. Write X=2^λ with countable-cylinder
topology. A family is universal if it meets every countable cylinder.
A signed witness W consists of κ countable partial binary maps such
that no total assignment extends κ of them. The earlier exact
tail/chain equivalence shows W iff an increasing κ-cover of X by
nonuniversal stages exists. W implies the negative arrow, but is
not known to be equivalent to it.

## 1. Overlapping windows with small cumulative capacity cannot work

Let ρ_n be a nondecreasing sequence of finite successor alephs
cofinal in λ with ρ_n>2^ω. Let I_n⊆λ be arbitrary overlapping windows,
not necessarily disjoint, covering λ or only part of λ. Let
r_n:2^λ→ρ_n depend solely on the restriction to I_n.
For each n, let σ_n=ν_n⁺ be the least infinite cardinal such that
ρ_n≤2^σ_n, and put δ_n=2^ν_n<ρ_n. The least cardinal is a
successor because ρ_n<λ and ρ_n>2^ω. These σ_n and δ_n are
nondecreasing.

Suppose

    |I_0∪...∪I_n| ≤ 2^σ_n                       (capacity)

for every n. In particular, this holds if |I_n|≤ρ_n for every n.
Let G⊆∏ρ_n be any eventual dominating family, with no assumption on
its cardinality. Form proposed stages

    F_g = {B⊆λ : r_n(B)≤g(n) for all sufficiently large n}.

**Theorem.** At least one F_g is universal. Thus these stages cannot
give the required omitting chain, even with arbitrary overlapping
or nested windows and arbitrary (possibly discontinuous) local
rank functions.

Proof. Put J_n=I_0∪...∪I_n, L_n=J_n\⋃_{i<n}J_i.
Choose a universal family H_n of total assignments on L_n with
|H_n|≤δ_n. This is possible by the existing small-extension theorem,
since |L_n|≤2^(ν_n⁺); it also covers empty layers by a singleton.
For any choice h_n∈H_n, assemble B by taking h_n on L_n and,
say, zero on λ\⋃J_n. Allow arbitrary values on the latter set as
well (these are ignored by every rank). Let H be the family of
all such assembled assignments.

H is universal: given any countable pattern, realize its restriction
on each L_n independently and set the remaining bits appropriately.
For fixed n the restrictions of H to J_n have cardinality at most

    ∏_{i≤n} |H_i| ≤ δ_n < ρ_n.

This uses finite products of the infinite δ_n; the global product
of choices can be much larger. Hence r_n[H] is bounded in the
regular ρ_n. Choose g_0(n) bounding it. Pick g∈G eventually
dominating g_0. All of H is contained in F_g, proving universality.

The same proof works with arbitrary cardinals δ_n≥ℵ₀ bounding the
local universal families whenever the finite prefix choice spaces
are smaller than cf(ρ_n). The displayed capacity condition is
sufficient, not asserted necessary. If it holds only after a
finite initial segment, discard the segment and reindex; eventual
bounds are unaffected. The rank family must dominate the whole
product (or at least the bound g_0); a family that merely covers
the image of r is not necessarily dominating.

If the windows are initial segments with |I_n|=ℵ_n and the rank
cardinal is ℵ_(n+1), this obstruction applies. Coupling via nested
prefixes is therefore not by itself an advance over independent
ranks. A window much larger than its rank budget, or a rank that
depends on the full tail, lies outside this result.

### Lean boundary

The implemented general theorem assumes a partition into countably
many pieces, piecewise universality, and a finite-prefix choice
space of size < cofinality of each rank order. The product assembly
is universal and the finite prefix cardinal bound gives one common
rank bound on the assembled family. The specialization to concrete
overlapping windows uses the above elementary cardinal arithmetic
and partition into new layers. It is not claimed kernel checked.

## 2. A topology obstruction to arbitrary global continuous coordinates

For every finite successor aleph ρ>2^ω, every countable-cylinder
cube has caliber ρ, as shown in DENSE-OPEN-RANK-COVER.md §4a.
In particular, for any rank r:X→ρ, if every sublevel
{x:r(x)≤β} is closed, then r is bounded.

Indeed, if r is unbounded, all these closed sets are proper and
each misses a nonempty cylinder. Their increasing union covers X,
contradicting caliber ρ. The same argument works if every proper
sublevel merely misses a nonempty cylinder, without closedness.

Consequently, even genuinely global coordinate ranks r_n into the
finite successor cardinals cannot build an omitting cover by
eventual domination if all their individual sublevels are closed.
Every coordinate is globally bounded, and some proposed stage is
the entire cube. Thus a successful scale-valued rank representation
must use discontinuous sublevel behavior in some coordinate.

There is also a direct quotient obstruction: a map invariant under
bounded modifications that depends only on a fixed bounded window
is constant. For B,C choose a bounded modification of B agreeing
with C on the window. Invariance and window dependence imply equal
values. More generally if each point has a bounded window determining
its value, apply the same argument to one such point and arbitrary C.
Hence nonconstant rank coordinates on the quotient from PR #46
cannot be computed from any bounded local certificate.

This does not rule out a global rank into κ with closed nowhere
dense sublevels, which is exactly the target of PR #46. Given
such a rank r and a strictly increasing mod-finite κ-scale f_α,
the map B↦f_{r(B)} satisfies

    f_{r(B)}≤* f_α iff r(B)≤α.

So if a scale is available, a global rank into κ and an eventual
scale representation are equivalent at this purely formal level.
The difficulty is construction of r, not its representation.

## 3. Constructive replacement: coupled pattern arrays with sparse good levels

A rank that is bounded on every assignment at every level is too
strong a local demand. The following scale-array criterion needs
only infinitely many bounded levels for each assignment, and
explicitly separates coherence of the constructed rows from the
coverage of all total assignments.

Let ρ_n be regular infinite cardinals, f_α (α<κ) a strictly
increasing eventual-cofinal scale in ∏ρ_n. On a COMMON universe I
of size λ, let p_{n,ξ} (ξ<ρ_n) be countable partial binary maps.
Assume:

(A) For every α<κ, for some integer N_α the union
    ⋃_{n≥N_α} p_{n,f_α(n)} is a consistent partial binary map.

(B) For every total B:I→2 there are infinitely many n such that
    M_n(B)={ξ<ρ_n:p_{n,ξ}⊆B} is bounded in ρ_n.

Then W holds, hence the negative arrow follows. For each α use the
union in (A) as its countable row. For B choose g_B(n) above
M_n(B) on the infinitely many bounded levels, with arbitrary
values elsewhere. Pick α_0 with g_B<*f_{α_0}. Strict eventual
increase implies g_B<*f_α for all α≥α_0. For each such α take a
bounded level n≥N_α beyond the eventual comparison threshold.
Its local pattern is not extended by B, so neither is the union.
Thus B extends only a bounded set of rows. Regularity of κ
converts this to W; repetitions can be removed by regularity.

The construction requires neither eventual boundedness of M_n(B)
nor a local universal density bound. Importantly, each level can
have an exceptional set

    E_n={B: M_n(B) is unbounded in ρ_n}.

For ρ_n a finite successor above continuum, local caliber forces
E_n nonempty for every n. Hypothesis (B) only says no point belongs
to all but finitely many E_n. If the supports at different levels
are disjoint, choosing a local exceptional assignment on each
level violates (B). Thus a solution by this mechanism necessarily
exploits coupling between local supports, while still retaining
the row coherence (A). Simply prescribing mutually inconsistent
fixed signs on overlapping supports might ensure (B), but would
break (A). Both constraints must be checked.

No construction of arrays satisfying (A) and (B) in arbitrary ZFC
has been found. This criterion is a concrete alternative attack,
not an assertion that such arrays exist. It differs from the
independent-cut localization criterion: it asks for a cofinal
scale of coherent partial assignments and tests only infinitely
many good levels for each total assignment. Its possible
equivalence or separation from earlier sufficient principles is
unestablished.

### 3a. The capacity obstruction also excludes these arrays

There is a further restriction on the constructive target. Suppose all
p_{n,ξ} have support in I_n and the capacity bound of §1 holds for
the overlapping windows I_n and the same regular ρ_n. Then (A) and
(B) of §3 cannot both hold, even though (B) only requires infinitely
many bounded levels.

Proof. Let H be the universal product of local families constructed
in §1. For every n the set T_n of traces of H on I_n has size
<ρ_n. For each trace t∈T_n, let M_n(t) be the set of ξ whose
local pattern p_{n,ξ} agrees with t (well defined because its
support is in I_n). For each t with bounded M_n(t) choose an
upper bound. Since |T_n|<ρ_n and ρ_n is regular, choose a single
g(n)<ρ_n above or equal to every such upper bound.

By scale cofinality select α such that g<*f_α. By (A) there
is a consistent countable union p of the selected local patterns
on a tail. Universality of H supplies B∈H extending p. For every
sufficiently large n, f_α(n)∈M_n(B|I_n) and f_α(n)>g(n).
The definition of g makes it impossible that this matching-index
set is bounded. Hence M_n(B) is unbounded at all sufficiently
large n, contradicting (B).

This proof only needs a single universal H whose traces on I_n
have size <ρ_n, not the particular layer construction. In
particular the array criterion does not magically defeat the
small-window capacity barrier. The required coupling must
involve windows exceeding the local small-extension budget
infinitely often, or no such representation by bounded windows.
This is a necessary restriction on this scale-array method only.
It does not rule out the method with larger overlapping windows.

## 4. Prior art and scope

See [Garti–Hayut–Shelah, On a problem of Erdős and Hajnal, v2,
25 June 2026](https://arxiv.org/html/2502.16625v2) for the known
filter-tail and PCF lifting arguments. In particular they prove
the consistency of the negative arrow with strong-limit SCH
failure, not its unconditional ZFC validity.
[Gitik–Shelah, On densities of box products](https://arxiv.org/abs/math/9603206)
separate countable-box densities at strong-limit aleph_ω;
[Knaster and friends I](https://blog.assafrinot.com/?p=4530)
addresses products and precalibers in related but distinct settings.
These references are context, not sources asserted to prove the
specific capacity obstruction or coupled-array criterion.
No exhaustive prior-art review, no priority claim, and no change
to the original conjecture or registry status.
