# When the partial-function construction can witness Erdős 1168

Put λ = ℵω and κ = λ⁺. Write N(κ) for the existence of a coloring of unordered pairs from κ by natural numbers with no κ-sized zero-homogeneous set and no positive monochromatic triangle. Write W(λ) for the existence of κ countable partial binary functions on λ such that no total binary function extends κ of them. Pairwise compatibility of partial functions is equivalent to having a simultaneous total extension.

The following paper arguments give a restriction on W, a model separating W from N even with 2^λ > κ and small continuum, and a necessary condition on the individual color graphs of every witness. The unrestricted ZFC question remains open. The Lean modules Caliber, CaliberAtOmega, and OmittingChain state the universal-extension results and the conditional transfer. The forcing argument and the individual-color conclusion below are paper proofs awaiting independent review.

## 1. From incompatible rows to colors

For each row p enumerate its domain without repetitions by a finite initial segment of ω or by ω. For α < β with incompatible rows choose the least code (i,j,b) for a common domain point occurring in position i of pα and j of pβ, with respective values b and 1−b. Assign the code a positive color. Give compatible pairs color zero.

If α < β < γ form a triangle with the same positive code, edges αβ and αγ show that positions j in rows β and γ name the same point. Edge βγ shows that position i in row β also names that point. Row β would assign it both b and 1−b. Hence W(λ) implies N(κ). This direct argument also works for partial functions on any set. The sorted-pair interpretation for shift graphs is in [the coordinate collision note](COORDINATE-COLLISION.md).

## 2. A small family of total extensions

Let ν be infinite, let σ = ν⁺, and let |I| ≤ 2^σ. There is a family of at most 2^ν total maps I → 2 extending every partial binary map with domain of size at most ν.

Choose distinct labels e(i) in 2^σ. Given a domain D of size at most ν, choose a set S ⊆ σ of size at most ν separating its labels, using one coordinate per distinct pair of labels in D. Specify the desired bits by a partial map h on 2^S with domain the traces e(i)|S for i in D. Decode (S,h) as a total map by assigning h(e(i)|S) whenever defined and zero elsewhere. There are at most σ^ν ≤ (2^ν)^ν = 2^ν choices of S and at most 2^ν choices of h for each S, since its graph has size at most ν in an ambient set of size at most 2^ν. This is the countable or small-support universal-extension construction in the spirit of Engelking–Karłowicz.

Suppose 2^ω < κ and λ fails to be a strong limit. Let σ be the least infinite cardinal with 2^σ ≥ λ. By König's theorem 2^σ cannot equal λ, since cf(λ) = ω ≤ σ. Hence 2^σ ≥ κ. Minimality and the small continuum give σ = ℵ_m = ν⁺ for some finite m ≥ 1. Then 2^ν < λ. Apply the preceding construction with I = λ. Pigeonholing among fewer than κ total extensions shows that every κ-indexed family of partial maps with domains of size at most ν has a simultaneously compatible subfamily of size κ. In particular W(λ) fails throughout this regime. The argument also applies to |I| = κ.

There is a graph interpretation. Suppose a graph on κ vertices has an edge cover by complete bipartite subgraphs with each vertex in at most ν of them. Discard empty bicliques. There are at most κ relevant indices by counting incidences. Each vertex records its side as a partial binary map on the biclique indices. Adjacent vertices disagree somewhere. Assign each vertex one of the preceding total maps extending its pattern. This properly colors the graph with at most 2^ν colors. Consequently on **every** κ-sized subset of the vertices of a witness to N(κ), every biclique cover of its positive support has κ vertices each belonging to at least σ bicliques. Otherwise delete the fewer than κ exceptions, restrict the cover, and obtain an independent set of size κ by regularity. This conclusion concerns covers of the positive support, where every biclique edge must be positive.

## 3. Exact classification under the local power equality

Assume 2^λ = κ. Then W(λ) holds if and only if λ is a strong limit or 2^ω ≥ κ.

For the large-continuum case use κ distinct binary functions on the same countable domain. For strong-limit λ enumerate all total maps λ → 2 as (tβ : β < κ). At stage α < κ write {tβ : β ≤ α} as an increasing countable union of sets F_n of sizes less than λ. Choose distinct, previously unused within this stage, points x_n,y_n < λ whose evaluation patterns on F_n agree. There are at most 2^|F_n| < λ patterns, so deleting the finitely many previously used points still leaves a repeated pattern. Assign x_n the bit 0 and y_n the bit 1. The resulting countable pα is extended by none of the tβ with β ≤ α. Each total map therefore extends fewer than κ rows. There are κ distinct rows, since otherwise regularity would make one row occur κ times and a total extension of that row would violate the bound. Section 2 proves the converse.

The relative-consistency example below separates W from N even outside this equality case.

## 4. A Cohen extension separating the two principles

Start in a model of GCH and take Θ = κ⁺. Force with Add(ω₁,Θ), using countable conditions on Θ × ω₁. In the extension,

**2^ω = ℵ₁, 2^ℵ₁ = 2^λ = Θ > κ, N(κ) holds, and W(λ) fails.**

Here are the preservation details.

1. Factor off the first κ Cohen coordinates. Under CH the forcing on either index set is countably closed and ℵ₂-cc. For the latter, the generalized Δ-system lemma gives an ℵ₂-sized Δ-system from ℵ₂ countable supports since (ℵ₁)^ω = ℵ₁. Thin to equal assignments on the countable root. These properties preserve cardinals and CH.
2. The first factor has size κ by ground-model GCH. A nice name for a subset of λ consists of λ antichains of size at most ℵ₁ with conditions from a set of size κ. The number of these names is bounded by κ^λ = (2^λ)^λ = κ in the ground model. The κ generic columns already give κ distinct subsets of ω₁. Thus the intermediate model has 2^ω₁ = 2^λ = κ. By the classical Erdős–Hajnal–Rado theorem there is a witness c to N(κ) in this intermediate model.
3. Work in that intermediate model. Countable closure of the first factor ensures that the tail still consists of all countable conditions on the remaining coordinates. Given κ tail conditions, their combined support I has size at most κ = 2^ω₁. Section 2 with ν = ω gives at most 2^ω = ℵ₁ total maps extending all their individual patterns. Regularity yields κ conditions extending compatibly to the same total map, in the sense that each is a restriction of that map. Each pair has a common forcing extension given by its union. This proves the κ-Knaster property of the tail. The total map itself need not be a condition.
4. A κ-Knaster forcing preserves a ground-model witness c on a regular κ. If a condition forced a κ-sized zero set, recursively choose κ distinct possible members and conditions below it forcing their membership. This is possible since fewer than κ ground ordinals cannot exhaust a set forced to have size κ. There are κ pairwise-compatible choices after thinning (allow repetitions by regularity). Any two corresponding ordinals then have color zero in the ground model, a contradiction. Positive triangles are absolute because they are finite.
5. In the full forcing, ground-model GCH gives Θ^λ = Θ. Indeed every λ-sequence of ordinals below the regular Θ is bounded, and every bound has size at most κ with κ^λ = κ. The entire forcing has size Θ, and the same nice-name count as in step 2 gives 2^λ ≤ Θ. The Θ generic columns give the reverse bound even at ω₁. Finally §2 applies with σ = ω₁ and excludes W(λ) in the final model.

The factor order matters. No κ-Knaster claim for the first factor in the GCH ground model is needed. The example concerns a non-strong-limit λ. Garti–Hayut–Shelah obtain their consistency result with λ strong limit, a different arithmetic requirement.

## 5. A necessary condition for every witness when 2^ω < κ

Let G_n be the graph of pairs of positive color n. For every A of size κ, every infinite μ < λ, and every finite set F of positive colors, there is an n outside F with χ(G_n[A]) > μ.

For each color in F, thin A to an independent subset of size κ in that color by the Erdős–Dushnik–Miller theorem. The alternative would be an infinite clique in a triangle-free graph. After finitely many thinnings the resulting B still has size κ. If all the other color graphs on A were μ-colorable, take a proper coloring of each on B. The vector of these countably many colors takes at most μ^ω values. For μ = ℵ_m at finite m, μ^ω = max(μ,2^ω): induct on m, using boundedness of each countable subset of a regular uncountable successor and counting the sequences below each bound. Thus μ^ω < κ. A fiber of size κ is independent in every positive color, a contradiction.

Conversely, any countable family of triangle-free graphs on κ satisfying this condition on every κ-sized subset yields N(κ) by giving a pair its first graph index plus one, or zero if absent. For a fixed candidate family this supplies a test on every large induced subgraph. It does not construct such a family in an arbitrary ZFC universe.

## Sources and status

- Erdős–Hajnal–Rado's local-power theorem and the modern strong-limit consistency result are described in [Garti–Hayut–Shelah, introduction, Theorem 0.1 and §2](https://arxiv.org/html/2502.16625v2).
- Universal families of extensions have classical antecedents in [Engelking–Karłowicz (1965)](https://doi.org/10.4064/fm-57-3-275-285). Related countable-box densities at ℵω are studied by [Gitik–Shelah](https://arxiv.org/abs/math/9603206). The density values alone do not determine caliber κ.
- The graph terminology follows [Pinto, Biclique Covers and Partitions](https://arxiv.org/abs/1307.6363). Background on generalized Cohen forcing and Δ-systems appears in [Martin Zeman's forcing exercises, §1](https://www.math.uci.edu/~mzeman/M285-11/fe-01-120121.pdf).
- These are AI-assisted paper proofs. Priority has not been established. The obstruction excludes one construction, and the forcing argument establishes a relative-consistency separation. The missing step for Erdős 1168 is a witness in arbitrary ZFC, or a relative-consistency proof of the positive arrow to establish independence alongside the known negative model.
