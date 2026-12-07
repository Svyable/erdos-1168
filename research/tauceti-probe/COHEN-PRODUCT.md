# A direct Erdős–Rado proof of the generalized Cohen chain condition

AI-assisted, 2026-12-07. This is a paper derivation plus Lean candidates
in Cohen.lean. No priority claim, no unconditional Erdős 1168 proof.
The generalized chain condition is classical; the point here is a
short dependency path through Tau Ceti's actual partition theorem,
rather than developing a separate generalized delta-system library.

## 1. Conditions and closure

For any site set X and infinite cardinal κ, a condition is a
functional graph p⊆X×2 with |p|<κ, ordered by reverse inclusion.
This presents Add(κ,X) with X interpreted as the set of bit sites
(e.g. X=κ×Θ for Θ columns). Because the graph is functional,
its cardinal equals its domain cardinal. If κ is regular, the
union of a descending chain of length <κ is functional and has
size <κ. Thus the poset is <κ-closed, hence <κ-distributive by
Tau Ceti's theorem. No regularity is needed for compatibility:
two conditions have a common extension exactly when they agree
on their overlapping domains. The union of two graphs of
size <κ is still <κ for infinite κ.

## 2. Pair coloring of an antichain

Let μ be infinite, and suppose each condition has graph size ≤μ.
For each condition p choose an injection l_p:p→μ.
If an antichain A had size >2^μ, well-order A and for each p<q
choose a conflict site x with p(x)=b and q(x)=c≠b. Color the pair by

    (l_p(x,b), l_q(x,c), b).

There are at most μ²·2=μ colors. The classical Erdős–Rado
relation (2^μ)⁺ → (μ⁺)²_μ yields three conditions p<q<r
with a common pair color. Denote the chosen conflict sites by
x_pq,x_pr,x_qr. Equality of the left labels for pq,pr implies
x_pq=x_pr by injectivity of l_p. Equality of the right labels
for pr,qr implies x_pr=x_qr by injectivity of l_r. The common
third color entry implies the left bits for pq and qr coincide.
But q's right bit in pq differs from that common bit, while
q's left bit in qr equals it. This contradicts functionality.

So every such antichain has size at most 2^μ, independently of X.
In particular Add(μ⁺,X) has the (2^μ)⁺-cc. Under 2^μ=μ⁺
it has the μ⁺⁺-cc. The bound is sharp if X contains μ sites:
all 2^μ assignments on a fixed μ-site domain form an antichain.

The imported theorem is Cardinal.erdos_rado at n=1 in
[Tau Ceti, audited 2026-12-06 snapshot](https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-06/TauCeti/SetTheory/Cardinal/Partition/ErdosRado.lean).
Its partition relation is about increasing tuples, so the
Lean candidate uses increasing Fin 2 and Fin 3 embeddings.
This is a positive partition theorem, not the negative EHR65
relation at issue in the parent problem.

## 3. Full-support products

Let |I|≤μ and each κ_i be infinite with κ_i≤μ⁺. Encode a tuple
of conditions as a single functional graph on the disjoint
union of the site types Σ_i X_i. Its size is ≤|I|·μ≤μ.
If two flattened graphs are compatible, their local graphs
agree at every overlap, hence they have coordinatewise common
extensions. Choice combines these into a full-support common
extension. Thus the flattening reflects compatibility.
An antichain in the product maps injectively to an antichain
in the larger graph poset. By §2 it has size ≤2^μ.
This argument works even when some κ_i are singular and
does not require any upper bound on the site sets X_i.

The Lean candidates include the compatibility-reflection
transfer, explicit dependent-sum encoding, and the final
product antichain bound.

## 4. A direct route to the Easton decision lemma (paper only)

A useful formulation avoids appealing to an entire generic
extension theorem as a black box. Let P have antichains of
size ≤μ, and Q be <μ⁺-closed, for infinite μ. Suppose
a relation D(i,p,q,x) gives possible decisions for a name,
is dense in P×Q for each i, monotone under strengthening,
and assigns equal values at compatible deciding pairs.
For |I|≤μ and a starting (p₀,q₀), one can strengthen only
the Q coordinate to q* so that the total range of possible
decisions below (p₀,q*) is of size ≤μ.

For one i, build an antichain of P conditions below p₀,
together with successively stronger Q conditions, so that
each chosen pair decides i. At stage ξ<μ⁺ first take a lower
bound of the preceding Q conditions (and the starting q).
If the P antichain is predense below p₀, stop. Otherwise pick
a P condition below p₀ incompatible with the entire current
antichain, then strengthen the pair to decide i and add its
P coordinate. The process cannot run for μ⁺ steps, by the
antichain bound. At the stopping stage there is a common
Q bound and a predense deciding P antichain of size ≤μ.

For an arbitrary deciding pair below (p₀,q), where q is the
common Q bound, its P condition is compatible with some
member a of the predense antichain. Its Q condition extends q,
which extends a's recorded Q condition. Hence consistency
forces its value to be one of the recorded antichain values.

Repeat the single-coordinate construction along a well-order
of I of order type ≤μ. At limit stages and at the end, take
a Q lower bound, which exists by <μ⁺-closure. Earlier decisions
remain valid under strengthening. The union of all the
recorded values has size ≤μ. If the value order has
cofinality >μ, this union is bounded.

This gives a dense set of product conditions that bound the
range of any such decision family, and is the direct
combinatorial core of the Easton preservation argument.
The decision-relation interpretation of actual forcing names
must be justified separately. The predense-front construction
has not yet been formalized in Lean; do not count it as one
of the module's checked declarations.

## 5. Application to the full-support Cohen test model

Work over GCH, with λ=ℵ_ω, κ=λ⁺, Θ=κ⁺, and ground poset
P=∏_{1≤n<ω} Add(ℵ_n, ℵ_n×Θ), using the site notation in §1.
The following paper calculations make explicit several M0
facts used in the earlier destruction notes.

* The whole product has antichains of size ≤2^λ=κ by §3
  with μ=λ. Every nonempty finite prefix ending at n has
  antichains of size ≤2^{ℵ_{n-1}}=ℵ_n by §3.
* A tail beginning at n+1 is <ℵ_{n+1}-closed by §1 and
  coordinatewise choice. In particular P is countably closed.
* The whole product has an antichain of size κ: choose in
  each factor a fixed site set of cardinal ℵ_{n-1}, take
  all bit patterns there, and form the full product. Its size
  is ∏ℵ_n=κ under GCH (the lower bound follows by the usual
  diagonal bound for families of ≤λ functions). Thus the
  Θ-chain condition is sharp and P is not κ-cc or κ-Knaster.
* |P|=Θ: each condition has a flattened graph of size ≤λ on
  Θ sites, so |P|≤Θ^λ=Θ (Θ=2^κ in GCH); there are at least
  Θ conditions already in the first factor.

For preservation of regular finite alephs ρ=ℵ_n with n≥2,
split before n: the prefix has antichain bound ℵ_{n-1},
and the tail is <ρ-closed. The decision-front proof above
(with the usual forcing interpretation) precludes a cofinal
map into ρ from any smaller ordinal. The first uncountable
cardinal is preserved by countable closure; ω is preserved
by forcing. Thus λ stays singular of cofinality ω. To preserve
regular κ, a putative shorter cofinal sequence of cardinality
<λ is ruled out by choosing a finite prefix bound ℵ_n at
least its length and applying §4 with the corresponding
closed tail. A cofinality equal to λ is impossible because
λ remains singular. Hence κ stays regular. All regular
cardinals ≥Θ are preserved by the Θ-cc, and singular cardinals
are preserved as limits of preserved smaller cardinals.
These are paper-level consequences using standard forcing
semantics and the chain-condition theorem.

The Θ-cc and |P|=Θ bound nice names for subsets of λ (and
each smaller cardinal) by (Θ^κ)^λ=Θ. There are Θ distinct
Cohen subsets at each uncountable factor. Hence the final
model satisfies 2^{ℵ_n}=Θ for n≥1 and 2^λ=Θ, while 2^ω=ℵ₁
and λ^ω=κ stay unchanged by countable closure.

This establishes the advertised arithmetic and antichain
calculations in paper form, and isolates what formalizing
the model requires: the already stated closure and
antichain candidates, a formal predense-front construction,
and sound interpretation in a generic extension. It does
not produce either partition relation in that model.

## Scope

The Lean source audits only the new combinatorial definitions
and theorems; no full forcing extension, Easton theorem or
partition-relation result is marked Lean-certified. Root
Mathlib/Comparator verification is independent of this probe.
