# Dense-open rank covers: an exact category formulation of the signed route

2026-12-07. AI-assisted paper proof; abstract cylinder implementation in
OmittingChain.lean is a Lean candidate until CI passes. No priority claim
and no unconditional solution of Erdős 1168.

Let λ=ℵω, κ=λ⁺, and let X be 2^λ with the countable-cylinder topology
(the Gδ modification of the ordinary Cantor cube). For a countable partial
binary function p, write [p]={B∈X:p⊆B}. These cylinders are nonempty clopen
sets and form a base. Write W(λ) for a κ-indexed sequence of countable
partial binary functions such that each total assignment extends fewer
than κ of the rows. Repetitions are permitted, but by regularity they
can be removed from a witness. W implies the negative arrow by the
existing signed separation theorem; the converse from the original
negative arrow is not known, and the earlier Cohen separation rules out
that converse in general.

## 1. Exact equivalence, including dense open sets

For any uncountable λ and regular κ>λ, the following are equivalent:

1. There are κ countable patterns p_α, each B extending fewer than κ.
2. There is an increasing κ-sequence F_α covering X, every F_α missing
   a nonempty basic cylinder.
3. There is an increasing κ-sequence of CLOSED NOWHERE DENSE subsets
   F_α covering X.
4. There are κ dense open sets U_α such that every B belongs to fewer
   than κ of them (equivalently, to none from some stage onwards).

(1) -> (2): set F_α={B:∀β≥α, B∉[p_β]}. This is an increasing closed
cover by regularity; [p_α] is disjoint from F_α.
(2) -> (1): choose one omitted cylinder [p_α] for each stage.
For B∈F_γ no p_α with α≥γ can be extended by B.
The argument works without regularity if one uses the explicit bounded
tail condition, as formalized in tail_pattern_failure_iff_chain.

The additional step (1) -> (4) is a small-copy saturation, not a claim
that every complement of a cylinder is nowhere dense. Partition λ into
ℵ₁ disjoint sets I_j, each of cardinal λ, and fix bijections
e_j:λ→I_j. Such a partition exists by infinite cardinal multiplication.
Let p_α^j be the copy of p_α on I_j. Define

    U_α = ⋃_{j<ω₁} [p_α^j].

This is open. Any basic cylinder [q] has countable support, so there
exists j for which I_j misses dom(q). The union q∪p_α^j is a valid
countable pattern and its cylinder refines [q] inside U_α. Thus U_α is
dense. For any B, its restriction pulled back along e_j is a total
assignment on λ, so the set of α with B∈[p_α^j] has size <κ. Taking the
union over ℵ₁≤λ<κ copies still has size <κ by regularity. Hence every
point misses all sufficiently late U_α.

(4) -> (3): define F_α=⋂_{β≥α}(X\U_β). Each F_α is closed and is
contained in the closed nowhere dense X\U_α. The tail property makes
the increasing family cover X. Finally (3) -> (2) holds since a
nowhere dense set misses a nonempty cylinder. This proves equivalence.

The stronger cover can be chosen symmetric under any permutation of
the ℵ₁ copies, acting via their fixed identifications with λ.

## 2. A quotient refinement at a strong limit

Now suppose λ=ℵω is strong limit. The group H of all bounded subsets
of λ under symmetric difference has size λ: there are at most
Σ_n 2^{ℵ_n}=λ such subsets and λ singleton subsets. It acts on X by
homeomorphisms B↦B△h.

Starting from the dense open U_α of §1 replace it by

    V_α = ⋃_{h∈H} (U_α△h).

This is dense open and invariant under every bounded modification.
For each fixed B, every B△h belongs to <κ of the U_α. Since |H|=λ<κ
and κ is regular, B belongs to <κ of the V_α as well. The tail
intersection of their complements gives an increasing closed
nowhere dense cover whose every stage is invariant under bounded
modifications.

Consequently W(λ) is also equivalent to a rank map on the quotient
P(λ)/[λ]^{bounded} into κ such that all pulled-back sublevel sets are
closed nowhere dense in the countable-cylinder topology. Indeed,
take the least α at which a point enters the cover; invariance
makes this rank well-defined on equivalence classes. Conversely,
the sublevels of any such rank give the cover of §1.

This is an exact target for a PCF-style construction on the quotient:
one must bound the rank of every total assignment and ensure every
countable cylinder has a refinement on which the rank exceeds α.
No such rank has been constructed in ZFC under SCH failure.

## 3. Why ordinary category or density bounds are not enough

There is always a small cover by closed nowhere dense sets in this
topology: fix A⊆λ of size ℵ₁. For every s:A→2 take the closed fiber
{B:B|A=s}. Every countable cylinder can be refined by specifying an
unused coordinate of A differently from s, so the fiber is nowhere
dense. These 2^ℵ₁ fibers cover X. In the strong-limit case their
number is <λ.

Thus the usual covering number of the nowhere dense ideal being
≤κ cannot establish (3). A cover by fewer than κ sets need not have
nowhere dense initial unions, and merely reindexing its members by κ
does not produce an increasing nowhere dense cover. The exact new
condition is a chain of length κ, not just an arbitrary category
cover. Similarly the established density ≥κ does not decide W.

## 4. Preservation and obstruction

For a ground-model witness W at regular κ, any forcing preserving κ
and having the κ-Knaster property preserves W. Otherwise choose
κ distinct ground row indices and conditions below a condition
forcing each row is extended by one name for a total assignment.
Knaster thins the conditions to κ pairwise compatible ones, so the
corresponding ground patterns are pairwise compatible. Their ground
union extends to a total assignment, contradicting W in the ground
model. This proof only uses pairwise compatibility, not existence
of a common forcing condition. It is the signed analogue of the
negative-arrow preservation proof in CALIBER-AND-COHEN-PRESERVATION.md.
The dense-open formulation can be rebuilt in the extension if κ
remains regular and λ remains uncountable with λ<κ; invariance under
bounded changes additionally requires the strong-limit arithmetic
in the extension. Ground open-set codes need not retain the same
point-set interpretation after forcing.

The converse route would seek a strong-limit SCH-failure model in
which the quotient rank cannot exist. This would refute W there,
but not automatically refute the original negative arrow. The
previous Cohen-model example explicitly separates those principles.

## 4a. A no-go theorem for coordinatewise PCF ranks

The quotient-rank criterion in §2 suggests using a scale in a product
of finite successor cardinals. The following obstruction is stronger
than the observation that an arbitrary scale of graph vertices can
lie inside independent sets: it rules out every independently
computed local-rank construction of the indicated form.

Assume 2^ω<λ=ℵω (in particular under strong limit). Let ρ be any
finite successor aleph with ρ>2^ω. Then EVERY countable-cylinder
cube 2^I has caliber ρ, regardless of the size of I.

Proof: take ρ countable patterns. The union J of their supports has
size ≤ρ. Let σ be the least infinite cardinal with ρ≤2^σ.
Since ρ>2^ω and ρ is a finite successor aleph, σ=ν⁺ for some
finite-index infinite ν and 2^ν<ρ. (There is such σ≤ρ by Cantor.)
The universal-extension lemma in CALIBER-AND-COHEN-PRESERVATION.md
gives a family of at most 2^ν total assignments on J realizing every
countable pattern: |J|≤ρ≤2^σ and σ=ν⁺. Regularity of ρ yields a
single total assignment extending ρ of the given patterns.
Extend it arbitrarily from J to I. This proves caliber ρ.

In particular for ANY function r:2^I→ρ, at least one sublevel

    L_γ={B⊆I:r(B)≤γ}

is universal for countable patterns. Otherwise pick a pattern omitted
by each L_γ. The chain covers 2^I and the omitted patterns violate
caliber ρ by §1 (the first two equivalent formulations apply without
the restriction ρ>|I|).

Now partition λ into arbitrary nonempty blocks I_n, and choose
regular finite successor alephs ρ_n tending to λ. Let
r_n:2^{I_n}→ρ_n be arbitrary local rank functions, and let
(f_α:α<κ) be any eventual-cofinal family in ∏ρ_n.
Define a proposed rank cover by

    F_α={B⊆λ: r_n(B∩I_n)≤f_α(n) for all sufficiently large n}.

For all sufficiently large n we have ρ_n>2^ω. Choose γ_n<ρ_n
such that the local sublevel at γ_n is universal; fill the finitely
many other coordinates arbitrarily. By cofinality pick α with
γ_n≤f_α(n) eventually.

**Then F_α is universal for countable patterns.** Given any such
pattern p on λ, restrict it to each block. At every sufficiently
late n use the universal local sublevel to choose a total assignment
extending p|I_n with rank ≤γ_n. On the other blocks choose any
extension. Their union is in F_α and extends p. This proves the claim.

Consequently no such coordinatewise cofinal-scale construction
can supply an omitting chain, even with wholly arbitrary local
rank functions, not just ordinal enumeration ranks. In particular
one cannot obtain the bounded-modification quotient criterion merely
by assigning separate ranks to the restrictions of B to the blocks
and then comparing that vector with a scale. A successful PCF
argument must introduce nonlocal coupling, a different notion of
rank, or genuinely stronger local tests. This theorem does not
exclude the cut-slalom or filter-tail routes, which do not require
local rank sublevels to omit every countable cylinder.

This is a paper-level obstruction, not a ZFC solution or a new
independence result. It uses only the previously proved
universal-extension estimate and regularity of finite successors.

## 5. Verification and next attack

The exact tail-to-chain equivalence and copy saturation are expressed
without topology imports in OmittingChain.lean using countable-cylinder
refinement and intersections of complements. The general abstract
copy theorem assumes a bound for J-indexed ranks and a fresh copy
for every countable support. The concrete cardinal partition and
bounded-flip quotient application above are paper arguments. No
claim that the complete quotient theorem is kernel checked.

Compare the standard caliber definition in [Some notes on topological
calibers](https://arxiv.org/abs/2302.12408), and the countable-box density
separation in [Gitik–Shelah, On densities of box products](https://arxiv.org/abs/math/9603206).
The latter computes densities in SCH-failure models, not the
monotone nowhere-dense cover. For the current state of 1168 see
[Garti–Hayut–Shelah, v2](https://arxiv.org/html/2502.16625v2).
The elementary copy argument may have earlier formulations; limited
search is not evidence of priority.

Next mathematical target: construct or obstruct the quotient rank
in a concrete strong-limit SCH-failure model, preferably one where
the countable-box density is κ or κ⁺, to separate the effects of
density and caliber. A generic ordinal scale without the cylinder
refinement property is insufficient.
