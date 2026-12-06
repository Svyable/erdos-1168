# Signed separation and the countable-Cohen caliber target

2026-12-06. AI-assisted research. No unconditional solution or priority claim. The elementary signed-transfer proof has a Lean candidate in Erdos1218/SignedSeparation.lean. The topological and cardinal statements below are paper proofs pending independent review. No Challenge or Comparator changes.

## 1. Direct transfer, without shift graphs or thinning

For any infinite cardinal κ and any set X, take pairs (A_α,B_α) of disjoint at-most-countable subsets of X, α<κ. Assume every κ-sized subfamily has a cross-intersection:

    (union_{α∈I} A_α) ∩ (union_{α∈I} B_α) ≠ ∅.

Enumerate each A and B by natural numbers, allowing repetitions and unused positions for finite/empty sets. Write a_α(i) and b_α(j), with equality tests only at occupied positions.

For α<β, give the edge color 0 if there is no cross-intersection; otherwise assign the least code of an occupied equality a_α(i)=b_β(j) or b_α(j)=a_β(i), with direction and the two enumeration indices encoded in a natural number and shifted by one.

For a positive monochromatic triangle α<β<γ in the first direction with fixed (i,j), the three equalities force a_β(i)=b_β(j) (compare the first and second equations, then the third). This contradicts internal disjointness. The reverse direction is symmetric. Every κ-sized set has a positive edge by hypothesis. Thus κ ↛ (κ,(3)_ω)^2.

Equivalently, failure of κ-Knaster for Fn(X,2,<ω₁) suffices for the negative partition relation, since a family of binary conditions has a pairwise compatible subfamily exactly when a single total function extends them all. **The transfer is unconditional in ZFC for arbitrary X, with no continuum assumption, local cardinal bounds, regularity, or thinning.** This improves the proof mechanism of COORDINATE-COLLISION.md §2A; the latter is still useful for the stronger small-alphabet shift representation. It does not prove the existence of a Knaster counterexample or necessity for 1168.

The Lean candidate states the transfer for enumerations into Option X, with none representing unused positions, using two directions of a fixed equality as the countable cover. It leaves the general countable-set enumeration and cardinal consequences as paper arguments.

## 2. Arbitrary base reduces to λ at its regular successor

Let κ=λ⁺>ω₁. If Fn(λ,2,<ω₁) is κ-Knaster, so is Fn(X,2,<ω₁) for every X.

Proof: take κ distinct conditions p_α. The union of their countable domains has size ≤κ; relabel it as a subset of κ. For α of cofinality ω₁, the set dom(p_α)∩α is bounded in α. On the stationary set E^κ_{ω₁}, use Fodor's lemma to find a stationary set S and fixed γ<κ such that dom(p_α)∩α⊆γ for α∈S (choose a regressive strict upper bound, ignoring α=0). Recursively select κ many α from S, each greater than γ and the suprema of all previously selected domains and indices; regularity permits this. Distinct selected domains intersect only within γ, since the earlier domain is below the later index. The restrictions to γ form a κ-indexed family. If fewer than κ distinct restrictions occur, one repeats κ times; otherwise use κ-Knaster on Fn(γ,2,<ω₁), which embeds in Fn(λ,2,<ω₁). Either way, a κ-sized subfamily agrees on overlaps in γ, and hence everywhere. This proves the claim. The converse by inclusion is immediate.

Consequently the target can be searched as failure of κ-Knaster for countably closed Cohen forcing on **any** base, not just on λ. In conventional notation Fn(X,2,<ω₁) is forcing-equivalent/isomorphic to Add(ω₁,|X|) for infinite |X|≥ω₁ after reindexing the bits. Do not confuse κ-Knaster failure with an antichain of size κ: the standard generalized Δ-system lemma gives the (2^ω)⁺-chain condition (indeed Knaster there), so in the difficult regime 2^ω<κ there cannot be a κ-sized antichain.

## 3. Exact decreasing-dense-open formulation

Let κ=λ⁺>ω₁ and λ be infinite. Write Y=(2^λ)_δ, the topology with basic cylinders [p] for countable partial binary p. The following are equivalent:

(i) Fn(λ,2,<ω₁) fails κ-Knaster.
(ii) Y admits a strictly or non-strictly increasing κ-indexed cover by proper closed subsets.
(iii) Y admits an increasing κ-indexed cover by closed nowhere dense subsets.
(iv) Y admits a decreasing κ-indexed family of dense open sets with empty intersection.

(i) ⇒ (ii): enumerate a witness p_α. Put F_α=Y \ union_{β≥α}[p_β]. These are closed and increasing, proper since p_α is a condition. Every total function extends fewer than κ p_β, so its set of matching indices is bounded by regularity, hence the F_α cover Y.

(ii) ⇒ (i): pick p_α with [p_α] disjoint from F_α. Every point belongs to some F_β and cannot extend any p_α for α≥β. Thus no point extends κ conditions in the indexed family; no condition can repeat κ times. Regularity allows extraction of κ distinct conditions.

For (i) ⇒ (iii), first transport the witness into each of ω₁ disjoint blocks of λ, each of size λ (possible since λ≥ω₁). Combine these into one family of size κ. Each point meets <κ members of each block family, hence <κ altogether. For every cylinder [q], the countable domain of q misses at least one block. Every tail of the combined family still contains a condition from that block and is therefore compatible with q. The union of every tail of cylinders is dense. Its closed complement F_α is nowhere dense, as required. (iii) ⇒ (ii) is immediate, and (iii) ⇔ (iv) by complementation.

This is a cofinality-spectrum question for **nested** dense opens; an ordinary covering number for nowhere dense sets alone is insufficient. In particular the cube can be covered by 2^ω₁ nowhere dense closed sets (fibers of restriction to a fixed ω₁-sized domain), which is <λ for strong-limit λ=ℵω, but these are not an increasing cover of length κ. Do not conflate the two notions.

## 4. Elementary density bound, and a conditional construction beyond the direct SCH enumeration

Assume λ is a strong limit of cofinality ω. Then d(Y)>λ. Given D⊆2^λ with |D|≤λ, write it as an increasing union of D_n with |D_n|<λ. In disjoint blocks X_n of sizes >2^{|D_n|} but <λ, choose distinct x_n,y_n having identical evaluation vectors on D_n. This is possible by the pigeonhole principle and strong limit; choose block sizes cofinal below λ if necessary. The countable condition p prescribing 0 at x_n and 1 at y_n for each n is extended by no member of D. Thus D is not dense. In particular d(Y)≥κ.

More generally, an increasing κ-indexed cover of 2^λ by sets of cardinality <d(Y) would suffice: take their closures, which are proper, and apply §3. For example if d(Y)=2^λ and cf(2^λ)=κ, this suffices even when 2^λ>κ. Neither the density equality nor the latter cofinality hypothesis is proved here. A more useful target is a cover by κ many increasing nondense sets not bounded in cardinality. If 2^λ=κ, the density bound alone gives the known case. It does not give a ZFC solution because a large density by itself is not a failure of caliber.

## 5. What not to import from the literature

* [Lambie-Hanson–Rinot, Knaster and friends I](https://arxiv.org/abs/1809.08480), abstract and Theorem D: ZFC examples at successor cardinals of posets with precaliber κ whose countable power is not κ-cc. This does **not** supply the required witness in countable partial binary functions; their arbitrary posets need not have signed-countable representations. Indeed a κ-antichain in their product cannot embed by incompatibility preservation into Fn(X,2,<ω₁) when 2^ω<κ.
* [Lambie-Hanson–Rinot, Knaster and friends III](https://doi.org/10.1017/jsl.2022.12) (journal title searchable): closed strong colorings at successors of singulars are valuable input, but positive-edge threshold relations can have triangles. A transfer must actually provide countably many signed conflict coordinates or triangle-free relations.
* [Dow–Shelah, Martin's Axiom and separated mad families](https://doi.org/10.1007/s12215-011-0078-7) and [Hrušák, Almost disjoint families and topology](https://www.matmor.unam.mx/~michael/preprints_files/rpgt-hrusak.pdf): classical Luzin gaps and separation modulo finite on ω are close analogues. They do not establish the κ-sized separation failure on λ in §1. The latter uses exact rather than modulo-finite separation; an inseparable-mod-finite witness would suffice but is not necessary.
* [Bielas–Kucharski–Plewik, Dimensional types and P-spaces](https://www.academia.edu/66085802/Dimensional_types_and_P_spaces): basic-cylinder description of the Gδ-modified cube, Baire-number results. Our nested-cover requirement is different.
* [On middle box products and paracompact cardinals](https://doi.org/10.1016/j.apal.2023.103332) (verify DOI against journal before citation; [publisher page](https://www.sciencedirect.com/science/article/pii/S0168007223000891)) and [Noetherian type in topological products](https://www.academia.edu/1067356/Noetherian_type_in_topological_products): related middle-box and covering-family invariants. No theorem establishing our nested cover found.
* [Garti–Hayut–Shelah](https://arxiv.org/abs/2502.16625v2): existing conditional 1168 results. No new priority claim; paper and formalized scope must be distinguished.

Searches were targeted to countable Cohen Knaster, Gδ-cube calibers, box-product calibers, and higher-cardinal Luzin separation. Results include abstract-level material only; exact priority and the relevant specialist literature are not exhausted. No direct result establishing or refuting κ-Knaster for this particular forcing in the SCH-failure case was located. The remaining proof target is explicit: construct an increasing κ cover of Y by proper closed sets, or a signed family as in §1, or identify a consistency obstruction and switch routes. In particular do not treat Δ-system failure as sufficient: κ distinct countable supports on λ cannot form a κ-sized Δ-system (nonempty disjoint petals would inject κ into λ), but they may all be labeled 0 and then be compatible.

