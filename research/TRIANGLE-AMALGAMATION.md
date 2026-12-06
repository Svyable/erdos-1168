# Beyond signed separation: three frontier reductions

Status: paper proofs and a Lean candidate for the catalogue transfer. Not a solution to 1168; no priority claim. Write λ=ℵω and κ=λ⁺.

## 1. Exact prior art and the signed obstruction

Shelah, Sh:620, *Special subsets of cf(μ)μ, Boolean algebras and Maharam measure algebras*, Definition 6.12 (printed pp. 53–54), defines Pr_{θ,σ}(η,μ): among η partial functions from μ to θ with domains of size <σ, one total function extends η of them. The negation of Pr_{2,ℵ₁}(κ,λ) is precisely the signed-family target in SIGNED-SEPARATION.md. Claim 6.14 relates similar finite-coordinate signed families to free caliber of Boolean algebra products. Section 6.11 reports consistency of positive caliber at a strong-limit singular successor, citing Gitik–Shelah. Do not infer the exact ℵω version from density alone; the relevant models and hypotheses need checking. PR #14 independently identifies a non-strong-limit Cohen model separating the signed obstruction from the desired partition relation.

Sources:
- https://arxiv.org/abs/math/9804156 (Sh:620, §§6.11–6.14).
- https://arxiv.org/abs/math/9603206 (Gitik–Shelah, density of countable-box Cantor cubes; density alone does not establish caliber).

Conclusion: the signed construction remains useful in regimes where its hypothesis holds, but cannot be a universal equivalence for 1168. Seek genuinely richer edge certificates.

## 2. Three-way amalgamation of edge decisions

Let P be a set of locally consistent partial decision objects. Write Allows(p,e,m) when p certifies that unordered edge e has positive label m (the numerical shift by one is immaterial). Assume no single object can certify all three edges of a distinct-vertex triangle with the same label.

A countable catalogue consists of families Q_n of objects and labels m_n. For each n, require that any three objects of Q_n have a joint extension preserving their edge decisions. Repetition is allowed. Require also that every κ-set contains a pair e and some p in Q_n with Allows(p,e,m_n), for some n.

Define G_n by e∈G_n iff some p∈Q_n certifies (e,m_n). Every G_n is triangle-free: three witnesses for a triangle would jointly certify a forbidden triangle. The union hits all κ-sets, so assigning the least applicable positive index (zero if none) solves the desired negative relation.

In fact joint consistency is needed only for triples of decisions on the three edges of a triangle with the specified label. The stronger all-triples catalogue version is formalized in TriangleAmalgamation.lean (CI must be checked separately).

### Forcing interpretation

Suppose a forcing P forces a negative witness on κ and preserves κ as a cardinal. If P is σ-3-linked, split it into countably many families each of which has a common extension for any three members. Catalogue the families together with each positive color of the name. Put an edge into a catalogue graph when some condition in the family forces its corresponding positive color. Ground-model full-size sets remain full-size, so each contains a positively colored pair decided by a condition. The previous argument gives a witness in the ground model. A condition forcing existence is enough, by restricting the forcing below it.

For uncountable regular κ, σ-3-linked forcing is κ-Knaster by pigeonhole. A ground witness is preserved by κ-Knaster forcing: given a name for a κ-sized zero set, choose κ distinct possible members with respective forcing conditions; a κ-sized compatible-in-pairs subfamily would give a ground-model κ-sized zero set. Thus σ-3-linked forcing cannot change the truth value of the negative relation at a preserved regular κ.

Examples: countable Cohen forcing (singleton catalogue); separable random forcing. For the latter choose a countable dense family in the measure metric. Every positive-measure Boolean element a has a positive approximant b with μ(a∩b)>2μ(b)/3. Three elements assigned to the same b intersect within b by the union bound. This gives σ-3-linkedness. Neither example establishes the unconditional relation.

More generally it is enough to catalogue *only selected positive decisions*, provided they still hit every ground-model κ-set. A forcing that produces a witness over a ground model satisfying the positive relation cannot have such a catalogue. This is a necessary complexity barrier and a candidate extraction test for a published forcing construction. Merely grouping Prikry stems by length does not ensure joint compatibility; verifying triangle-specific compatibility is the real target. Ordinary σ-linkedness is insufficient for this proof because pairwise compatibility need not imply triple compatibility.

## 3. Local triangle-link refinement

Let E_n, n<ω, be coarse undirected edge sets on the well-ordered vertex set κ. Their union must hit every κ-set. For a vertex γ define its backward link at n: the graph on {β<γ : βγ∈E_n}, with edges αβ inherited from E_n.

**Sufficient criterion:** each backward link has a countable proper vertex coloring f_{n,γ}. Refine any edge βγ (β<γ) of E_n by the pair (n,f_{n,γ}(β)). In overlaps choose the least n. If α<β<γ formed a triangle in a single refined color, α,β would be adjacent vertices in the backward link at γ of that coarse color, but would have equal proper colors. Contradiction. Coverage is unchanged, and there are countably many refined colors.

This admits coarse classes containing triangles, unlike the earlier least-adjacency construction. In existential form the condition is also necessary: use the original triangle-free positive classes, whose links are edgeless. The useful new burden is finding a natural coarse family with a tractable link bound, not asserting that such a family has already been constructed.

Alternative finite-forbidden-color certificate: for each n and β<γ in E_n, suppose only finitely many α<β form a triangle αβγ in E_n. Well-order its edges by larger endpoint then smaller endpoint. When coloring βγ, the other two edges of every such triangle have already been colored. Forbid their shared color if they agree, a finite set. Assign the least natural not forbidden. Every triangle is broken at its last edge. Combine over n. This route does not require coloring entire links.

Research test for strong colorings: prune a strong coloring to coarse edge sets that retain union coverage and prove one of these ordered local bounds. Uniformly high chromaticity or a large-set-hitting strong coloring alone does not prove either bound. A single graph hitting every κ-set contains arbitrarily large finite cliques: recursively choose a vertex with κ neighbors in the current κ-set (otherwise greedily construct a κ-sized independent set, by regularity). Thus imposing a uniform finite clique bound on every independently large-set-hitting fiber is impossible. The union, not each fiber, is what must hit every large set.

## 4. Universal obstruction for chromatic-small cofinal families

Let G be any triangle-free graph with infinite chromatic number θ. Each open neighborhood is independent. There is an induced matching of size θ: at stage α<θ remove all the neighborhoods of the endpoints already chosen, including those endpoints (each is in the neighborhood of its matched partner). The removed graph has chromatic number at most 2|α|, or a finite bound at finite stages. The remainder cannot be independent, since then the whole graph would have chromatic number <θ. Choose an edge of the remainder. The induction produces θ pairwise disjoint edges with no cross edges.

Consequently there are at least 2^θ maximal independent sets, by choosing one endpoint of each matching edge and extending the resulting independent set to a maximal one. Distinct choices cannot extend to the same independent set. If |V(G)|=θ the number is exactly 2^θ.

More directly, let μ be infinite with μ<θ, and suppose a family (H_α:α<θ) consists of μ-colorable vertex sets (repeat elements for smaller nonempty families). Recursively choose v_α outside H_α, all earlier selected vertices, and all their neighborhoods. The union of these forbidden sets has chromatic number ≤ μ+|α|+|α|, interpreted as a cardinal sum, which is <θ even when θ is singular. Hence an eligible vertex exists. The resulting independent set is contained in none of the H_α.

Thus any family of μ-colorable sets cofinal even just for independent sets has cardinality >θ. This is a general limitation of the chromatic-localization route, not peculiar to shift graphs. It is only a lower bound, not an exact value for cofinality by 2^θ, and it does not itself settle any mixed-product PCF lower bound.

## 5. Next discriminating tests

1. Identify a specific forcing name for a negative witness, and either construct its countable triangle-amalgamating catalogue or isolate a triangle-shaped incompatibility blocking extraction.
2. For an explicit walk/scale/strong coloring, calculate its backward links, or bound the number of earlier completions of a fixed edge after pruning. Prove large-set coverage separately.
3. Do not spend further effort proving a universal signed-family theorem in the regimes where the known obstruction excludes it. Explore richer edge certificates instead.
4. Keep conditional results and Palomar's existing verified target separate. No proof of the unconditional existence of any of these certificates has been obtained.

Related starting literature: Lambie-Hanson–Rinot, *Knaster and friends* and *On the strength of the weak forms of the axiom of choice* (use exact individual paper statements when importing results); Sh:620 above; the published 1168 forcing results discussed in the existing repository. No claim that the elementary transfer or matching arguments are new in the literature.
