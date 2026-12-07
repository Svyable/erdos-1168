# Countable-anchor closure closes the local-witness route

2026-12-07. Paper proof and candidate Lean implementation. The result is
a positive partition bound at general cardinals, NOT the positive
relation at ℵ_(ω+1), and does not solve Erdős 1168. The partition bound is classical (EHR 1965, §7, Theorem 1);
the countable-anchor proof is a closed-hull presentation.

## Theorem

For infinite μ and any cardinal θ > μ^ℵ₀,
    θ → (μ⁺,(3)_ω)^2.
In particular μ^ℵ₀=μ implies μ⁺ → (μ⁺,(3)_ω)^2.

Proof: let c be a countable coloring with no positive monochromatic
triangle. Suppose all zero-homogeneous sets have size ≤μ. For each
R⊆θ fix a maximal zero-homogeneous subset M(R)⊆R (Zorn). Every
y∈R\M(R) has a positive edge to some z∈M(R), and |M(R)|≤μ.

Put η=μ^ℵ₀, so η≥ℵ₁ and η^ℵ₀=η. For a partial sequence of anchors
a:ω→θ∪{undefined}, define
 R(a)={y: for every defined a(n), a(n)≠y and c(a(n),y)=n+1}.

Construct a set D of size ≤η closed under the operation
a↦M(R(a)) for all anchor sequences supported on D. Start with ∅
and at each stage adjoin the maximal zero sets for all patterns
from the earlier union. There are at most (η+1)^ℵ₀=η patterns,
each adding ≤μ vertices, so each stage and the union of ω₁ stages
have size ≤η. Regularity of ω₁ guarantees each countable pattern
in the union appeared in an earlier stage. This gives the closure.

Choose y∉D, possible since θ>η. For each n for which some vertex
x∈D sees y in color n+1, let a(n) be one such x; otherwise leave
a(n) undefined. Then y∈R(a) and M(R(a))⊆D.
Maximality gives z∈M(R(a)) with c(z,y)=n+1 for some n.
This makes a(n) defined. As both z,y belong to R(a), the distinct
vertices a(n),z,y have all three edges color n+1: contradiction.

This is a direct ZFC proof. The analogous proof with a countably
closed elementary submodel M of size η follows by choosing all
anchors for one y∉M, and reflecting the maximal zero set of the
anchor-defined region. No model theory is needed in the Lean route.

## Consequences for Claim R (PR #48 and PR #20)

Let λ=ℵω and assume 2^ℵ₀<λ. For every sufficiently large finite n,
ℵ_n^ℵ₀=ℵ_n, by the usual finite induction on successor alephs:
every countable sequence into a regular uncountable successor is
bounded, so κ⁺^ℵ₀≤κ⁺·κ^ℵ₀. Start from ℵ₀^ℵ₀=2^ℵ₀.
Thus ℵ_(n+1)→(ℵ_(n+1),(3)_ω)^2 for all sufficiently large n.
In fact for every fixed finite m≥1, even without that induction,
ℵ_(m-1)^ℵ₀=max(ℵ_(m-1),2^ℵ₀)<λ, so every sufficiently large
finite-index ℵ_n has a zero-homogeneous ℵ_m-set or a positive
monochromatic triangle.

Consequently the local negative hypotheses of Claim R cannot hold
infinitely often in the small-continuum regime, in ANY model.
This includes the constant large Cohen-product residual model.
The Claim R implication itself can still be valid as a conditional
statement; its hypothesis is impossible, so it cannot produce a
witness. This is stronger than the previous R-limit argument using
2^ℵ_(m-1) and does not require strong limit.

The finite-aleph consequence is paper-level here; the main positive
bound and successor case are candidate Lean declarations. It also
does not block variable-size local target schemes or local
filter-positive negative relations (GHS uses the latter).
At λ=ℵω, λ^ℵ₀≥λ⁺ by König, so the theorem does not decide 1168.

## Prior art and scope

The bound follows from the classical ramification theorem, EHR 1965,
§7, Theorem 1 (pp. 106–107): take the regular resource
c=(μ^ℵ₀)⁺, the zero target μ⁺, and b=ℵ₁ with countably many
positive colors, then restrict the positive target to triangles.
The branching cardinal is μ, so μ^|d|<c for every d<ℵ₁.
Larger resource cardinals follow by restriction. Thus the contribution
here is the Lean proof and its application to Claim R, not novelty of
the partition bound. Source: https://www.renyi.hu/~p_erdos/1965-14.pdf
(extracted text consulted; page-image retrieval was unavailable).
See Erdős–Hajnal–Rado, Partition relations for cardinal numbers,
Acta Math. Acad. Sci. Hungar. 16 (1965), 93–196,
https://doi.org/10.1007/BF01886396; and the classical closed-hull
proof of the Erdős–Rado theorem. Garti–Hayut–Shelah,
https://arxiv.org/html/2502.16625v2, introduction and §2, explicitly
explain why their singular-local-negative lifting route does not
apply below ℵω and instead use filters on regular cardinals.
The present application to Claim R and the countable-anchor proof
were independently derived in this research pass, not asserted
new in the literature. Further historical comparison of proof presentations remains outstanding. Compare the earlier maximal zero set
and prescribed-center lemmas in PR #41 and #50.

Lean: AnchorClosure.lean reuses exists_zero_cover. Candidate proofs
of no_outsider_of_closed, exists_closed, large_zero_above_power and
ramsey_succ_of_countable_power. Exact-head CI and axiom audit required;
no new axioms, sorry placeholders or external forcing imports in
the intended Solution. No registry or upstream claim.
