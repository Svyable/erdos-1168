# Coordinate collision, cut localization, and a PCF obstruction

Research note, 2026-12-06. AI-assisted. The paper arguments below are candidates for independent review, not priority claims. The abstract least-adjacency lemma has a Lean candidate; the shift-graph and cardinal-invariant arguments are paper-only. The original Erdős 1168 ZFC question remains open.

## 1. Remove the first-difference restriction

Let κ = λ⁺, λ = ℵω. Let (G_n : n < ω) be triangle-free graphs on alphabets X_n. For L ⊆ ∏ X_n of size κ, define c(x,y) = 0 if no coordinate is adjacent, and otherwise let c(x,y) = n+1 for the least n where x(n) and y(n) are adjacent in G_n.

A positive monochromatic triangle would project to a triangle in G_n (adjacency implies distinctness). A zero-homogeneous A ⊆ L is exactly a set whose projections π_n[A] are independent in every G_n. Hence the sufficient and necessary condition **for this coloring on these rows** is

    |L ∩ ∏ I_n| < κ for every sequence of independent sets I_n ⊆ X_n.

This is weaker than first-difference success for the same rows: every edge detected by first difference is detected somewhere by the new rule. Strictness as a pair-level rule is trivial: two rows can have nonadjacent distinct vertices at coordinate 0 and adjacent vertices at coordinate 1. No strict implication between existential principles follows. This is the standard union-of-graphs idea; the [2026 working report](https://erdosproblemaday.com/report/1168) already gives an exact countable free-cover matrix reduction, so do not claim novelty for the abstract coloring lemma. The specific point is to focus the product construction on independent boxes rather than independent-successor trees, with no prefix cardinality bound. The abstract reduction is in Erdos1218/CoordinateCollision.lean.

## 2. Specialize to shift graphs: a binary nonextension problem

For an infinite ordinal θ, use the classical shift graph on pairs (a,b), a<b<θ. Two pairs are adjacent iff the second endpoint of one is the first endpoint of the other. It is triangle-free: orient edges by increasing first endpoint; a directed 3-cycle is impossible, and a transitive triple x→y→z with x→z forces the first endpoints of y,z equal, also impossible.

For B ⊆ [θ]² (ordered increasingly), B is independent iff its first-endpoint set P and second-endpoint set Q are disjoint. Indeed an intersection gives a shift edge; conversely every edge witnesses an intersection. Thus every independent set is contained in a cut C_D = {(a,b): a<b, a∈D, b∉D}, for D⊆θ, and each cut is independent.

Choose increasing θ_n cofinal in λ, and L of κ distinct rows of increasing pairs in ∏ [θ_n]². Each row x specifies a countable partial binary function p_x on the disjoint union of the θ_n: it assigns 0 to its first endpoint and 1 to its second at each level. Two rows are compatible as partial functions iff they have no shift adjacency at any level. Thus the following are equivalent:

* every κ-sized subset of L contains a shift collision;
* no sequence of cuts captures κ rows;
* every total binary function on the disjoint union extends fewer than κ of the p_x;
* the family of p_x has no κ-sized pairwise compatible subfamily.

The last equivalence uses that pairwise compatible partial functions have a common union, extendible to a total function. This is a restricted failure of the κ-Knaster property for countable partial binary functions, with exactly two points of opposite signs in each level, ordered by their endpoints. It is **not** asserted to follow from failure of Knaster for the unrestricted poset, nor to be equivalent to all of 1168. It gives a precise search target in splitting, generalized Luzin families, countable-support products and compatibility graphs. An arbitrary pair of endpoints cannot be swapped without changing its binary condition.

## 2A. Unrestricted countable partial functions suffice: a Knaster/caliber reduction

The restriction to ordered two-point-per-level conditions in §2 can in fact be removed after thinning. Suppose λ has countable cofinality, κ=λ⁺ and 2^ℵ₀<κ. Let P=Fn(λ,2,<ω₁), the set of countable partial binary functions, ordered by extension. If P fails κ-Knaster, then the negative relation follows using a countable product of shift graphs of sizes <λ. Conversely, a collision witness of §2 produces a failure of κ-Knaster for P (identify the disjoint union of the alphabets with a subset of λ).

Proof of the new forward direction: take κ distinct conditions p_α with no κ-sized pairwise compatible subfamily. Conditions with no zero points are mutually compatible; the same holds for conditions with no one points. Discard these two subfamilies, each of size <κ. Write each remaining condition's nonempty zero and one domains as enumerated sequences a_α(i), b_α(j), i,j<ω, allowing repetitions for finite domains. For each α record (1) the orientation a_α(i)<b_α(j) or the reverse for every (i,j) and (2) an index of a fixed increasing sequence of cardinals λ_m tending to λ that bounds each endpoint of both enumerations. There are at most 2^ℵ₀ such patterns (countably many binary and natural values). Regularity of κ gives a subfamily of size κ with a fixed pattern.

Use one graph coordinate for each pair (i,j), a countable index set. Its alphabet is the shift graph on increasing pairs from the fixed common bound for the two endpoints, strictly below λ. For each remaining α its coordinate is the sorted pair consisting of a_α(i) and b_α(j). At any one coordinate all rows use the same orientation of the signs. Hence two rows are incompatible as partial functions exactly when some coordinate has a shift collision: any disagreement is an equality a_α(i)=b_β(j) or the reverse, and uniform orientation puts the common endpoint in opposite positions. Conversely any shift collision joins opposite signs. Rows are distinct since the sorted pairs plus the fixed orientation recover both endpoint enumerations and thus their conditions. The row family now satisfies §1. No assumptions about local GCH or PCF were used in this translation.

Thus, when 2^ℵ₀<κ, **existence of a small-alphabet shift-collision witness is equivalent to failure of κ-Knaster for countable partial binary functions on λ**. This does not establish equivalence with all of Erdős 1168, or prove Knaster failure in ZFC. If 2^ℵ₀≥κ, the original relation already has the classical binary first-difference witness.

Topological form: in the Gδ-modification of the Cantor cube 2^λ (basis cylinders specifying countably many bits), κ is a caliber iff every κ-indexed family of nonempty basic cylinders has a κ-sized subfamily with nonempty total intersection. Pairwise compatibility of their partial functions implies simultaneous compatibility by taking the union. For regular κ, repetition of basic conditions causes no issue: either one occurs κ times or there are κ distinct conditions. Thus the precise sufficient topological target is **failure of caliber λ⁺ in the Gδ-modified Cantor cube 2^λ**. This is not the ordinary product topology, whose finite-support basis satisfies much stronger chain conditions. See [On middle box products and paracompact cardinals](https://www.sciencedirect.com/science/article/pii/S0168007223000891) for related box topologies, and [Some notes on topological calibers](https://arxiv.org/abs/2302.12408) for caliber conventions. These sources were found by search/abstract review and are not cited as proving the target failure. The translation above is paper-only; no priority claim.

This directs the literature search toward countable-support cylinder families, calibers of Gδ-modified cubes, generalized Δ-system failures, and preservation of Knaster across singularizing forcings. In particular, a density bound ≥κ alone is not caliber failure; a κ-sized family with no point lying in κ members is required.

## 3. A local counting theorem for chromatic slaloms

Fix an infinite μ, δ=2^μ and θ=δ⁺. The shift graph on [θ]² has chromatic number > μ: if μ colors suffice, assign to each endpoint b the set S_b of colors on incoming pairs (a,b). For any a<b the color of (a,b) is in S_b but not S_a, contradiction to θ>2^μ.

More generally let H ⊆ [θ]² be μ-colorable, and fix a proper coloring of H into μ. Define S_b using incoming pairs in H. If (a,b)∈H, then S_b is not a subset of S_a. In particular no edge-pair in H joins two endpoints of the same signature.

**Claim:** H contains C_D for at most 2^δ choices of D⊆θ (in particular, at most θ if 2^δ=θ).

Proof: in any one signature fiber F, C_D⊆H forbids a<b in F with a∈D and b∉D. Therefore D∩F must be a final segment of the well-ordered fiber. Each fiber has at most θ+1=θ possible final segments; at most δ fibers exist. So there are at most θ^δ=2^δ choices of D: 2≤θ≤2^δ gives both inequalities by exponentiation. In particular θ^δ need not equal θ; this refinement is essential without local GCH.

There are 2^θ distinct nonempty cuts: take D containing 0 and omitting 1; for each b>1 the presence of (0,b) recovers whether b∉D. Consequently **if 2^δ<2^θ**, any cofinal family of μ-colorable subsets under containment has at least 2^θ members (each covers ≤2^δ of these cuts), and the trivial upper bound is 2^θ. When the powers plateau, this counting argument does not calculate the local cofinality. The conditional exact local result uses only cardinal arithmetic and the classical shift graph. No priority claim.

## 4. Product lower bound: a warning about the earlier full cofinality target

Assume λ is a strong limit of countable cofinality. Pick cofinal increasing μ_n<λ, δ_n=2^{μ_n} and θ_n=δ_n⁺<λ. Assume the local gaps permit regular ρ_n with 2^{δ_n}<ρ_n≤2^{θ_n} (e.g. θ_n⁺ when GCH holds at δ_n and θ_n). At each n index ρ_n distinct nonempty cuts C_{n,ξ}. For a sequence H=(H_n) of μ_n-colorable sets let

    B_H(n) = { ξ < ρ_n : C_{n,ξ} ⊆ H_n }.

By §3, |B_H(n)|≤2^{δ_n}<ρ_n, so g_H(n)=sup{ξ+1: ξ∈B_H(n)} < ρ_n. For every f∈∏ρ_n, if the eventual-membership box E(C_f) is contained in E(H), then C_{n,f(n)}⊆H_n for all sufficiently large n. Otherwise choose a row in ∏ C_{n,f(n)} outside H_n at each of infinitely many failure coordinates, using nonemptiness at every other coordinate. Thus f<*g_H.

It follows that any family of chromatic boxes cofinal for the independent-cut boxes has size at least cof(∏ρ_n, ≤*). In particular the full chromatic-box ideal cofinality is at least this PCF-type product cofinality. The same bound transfers to the earlier tree-slalom ideal when the cardinality of the level-n prefix set is at most μ_n, by replacing H(s) with its union over prefixes of length n (still μ_n-colorable). If a given product has true cofinality > κ, **that choice of parameters cannot prove the earlier cof(J)=κ hypothesis**. This is a conditional obstruction to one sufficient route, not an obstruction to a direct cut-avoiding family L or to Erdős 1168. No claim that all choices of θ_n fail under SCH failure.

For example, under GCH below λ, one can align θ_n⁺ with suitably spaced finite successor alephs. Investigate which sequences support tcf>κ versus the classical existence of sequences with tcf=κ. Do not infer the actual tcf of a specified sequence from mere SCH failure. A more modest target is a family L avoiding independent boxes directly, rather than a cofinal family of all chromatic slaloms.

## 5. Prior-art map and proposed attacks

* [Garti–Hayut–Shelah, arXiv:2502.16625v2](https://arxiv.org/abs/2502.16625v2): conditional negative relations, filter/PCF lifting and stick. Their construction already implies the least-adjacency criterion; the replacement does not assert their consistency proof is unnecessary.
* [Erdős–Hajnal, shift graph reference (1968)](https://www.renyi.hu/~p_erdos/1968-04.pdf) and [On generalized shift graphs](https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/226/2/88526/on-generalized-shift-graphs): the high chromatic triangle-free local graph is classical.
* [Eisworth, Getting more colors II](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/getting-more-colors-ii/0BBD470F1D1B23FBBD936A8A5B58B544): ZFC strong coloring theorems at successors of singulars. Investigate whether rectangle-to-square transformations force a collision in restricted row families. Ordinary strong coloring alone does not certify triangle-freeness.
* [Lambie-Hanson, Covering Matrices, Squares, Scales, and Stationary Reflection](https://doi.org/10.1184/R1/6715466): coherent local small sets and reflection principles; seek local hitting multiplicity bounds for scheduled stick. Do not assume CP or S implies the schedule.
* [Slalom numbers, arXiv:2406.19901](https://arxiv.org/abs/2406.19901) and [Dominating numbers at singular cardinals, arXiv:2508.12018](https://arxiv.org/abs/2508.12018): related localization and domination machinery, not established theorems for the chromatic cut invariant above.
* [Meeting numbers and pseudopowers](https://doi.org/10.1002/malq.201900039): possible PCF connection. The necessary cofinality bound above is elementary; an actual calculation of the restricted box-avoidance invariant would be new work.
* [May the successor of a singular cardinal be Jónsson?](https://doi.org/10.1007/s40574-025-00525-z): modern survey of strong coloring and stick-related hypotheses. Check exact assumptions before importing any implication.

Prior-art coverage here is title/abstract and selected search-result review, not exhaustive mathematical literature review. The local cut-counting bound, conditional product lower bound, and restricted binary nonextension reformulation were not located in this search; absence is not novelty evidence.

Complementary work: [PR #9](https://github.com/Svyable/erdos-1168/pull/9) develops the stronger partition-refinement / mixed-cardinal localization calculation, including independent binary cut families. Its paper results and Lean build require their own verification. Treat §2A here as the distinct Knaster/caliber route; do not duplicate the full localization formalization. Shelah's [Sh:620](https://arxiv.org/abs/math/9804156) is important prior art identified in that parallel branch.

Next: independently review §2A and §3–4; formalize shift-cut independence and counting; compare restricted Knaster failure with stick and small-support guessing; build or refute a κ-sized family of ordered two-point-per-level conditions with no κ common extension. Preserve the independent Palomar Challenge targets until additional results pass independent comparison and provenance checks.

## Follow-up: direct signed separation

See [SIGNED-SEPARATION.md](SIGNED-SEPARATION.md) for the direct two-direction cross-collision proof, the arbitrary-base reduction, and an exact nested nowhere-dense-cover characterization. The direct transfer removes the thinning assumptions in §2A when only the negative partition relation is sought; small-alphabet shift representation remains a separate claim.
