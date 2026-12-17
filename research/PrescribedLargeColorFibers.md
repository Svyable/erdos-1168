# Hereditary rainbow fans with large repeated-color fibers

**Written ZFC consequence of the prescribed-endpoint lemma; independent Lean formalization pending.** Let c color pairs by natural numbers with no positive monochromatic triangle. Let μ be infinite and A a vertex set with the hereditary hypothesis

    for every S ⊆ A, if |S|>μ then c is not constantly zero on [S]².

Use the [prescribed rainbow endpoint theorem](https://github.com/Svyable/erdos-1168/blob/c5e34f7ac7da3336b2be9d62dc21194c48b1810d/Erdos1218/PrescribedEndpoints.lean) on its exact branch: it produces D⊆A of size ≤μ such that every y∈A\D has countably infinitely many neighbors in D with distinct positive c-colors. Its assumption is the displayed hereditary statement, not merely that there is a positive edge in A.

## Iteration and counting

Recursively apply that theorem μ times on the subspace remaining after all previous center pools are removed. Those restrictions inherit the hypothesis; each intermediate union has size at most μ. Let D be the union of the resulting disjoint pools. Then |D|≤μ and each y∈A\D has one infinite rainbow fan in each pool. Order the fans as sequences. If the vertices are ordinals below κ=μ⁺ and A has size κ, one can even choose successive pools from increasing tails (the previous pools' union is bounded in κ), retain only endpoints above sup D, and thin each infinite fan to an increasing ω-subsequence. This optional refinement is not needed for the counting.

Fix any uncountable regular θ≤μ and any positive finite m. Select θ pools. Among the countably many possible ordered length-m color prefixes, one prefix appears in θ pools, by regularity. Its m entries are distinct and positive. For every y∈A\D, therefore, infinitely many positive colors each occur on at least θ edges from y into D. If μ≥ℵ₁ the same conclusion for θ=ℵ₀ follows by using θ'=ℵ₁. There is no assertion at a singular θ from this pigeonhole argument alone. At μ=ℵω the conclusion applies to every θ=ℵ_n for finite n, including ℵ₀ by the preceding argument.

For fixed m,θ and |A|=μ⁺, a single ordered prefix works for μ⁺ endpoints: thin to equal chosen prefix, among countably many possibilities. If θ>2^ℵ₀ is regular one can use the same argument on whole infinite color sequences, giving θ disjoint rainbow fans with identical ordered color sequences through each of μ⁺ endpoints. Under 2^ℵ₀<μ⁺ the endpoint thinning may be carried out for any countable list of such scale requests simultaneously, since a countable array of natural-number sequences has at most continuum many values.

## A stronger zero-set test

In particular, if every candidate D⊆A of size ≤μ has an outsider with only finitely many positive colors seen at multiplicity ≥θ for one fixed regular uncountable θ≤μ, a zero-homogeneous subset of size >μ exists. This permits infinitely many sparse colors, unlike a test requiring a finite palette on D. To see strictness of that distinction when |A|=μ⁺, choose separate anchors a_n and color each edge from a_n to a nonanchor with n+1, all other edges zero. Positive color graphs are stars. Every D has an ordinary outsider with each positive color occurring at most once; yet taking D to be all anchors defeats the bounded-palette test. The example itself already has a large zero set and is not a counterexample to #1168. The general theorem does not show that all admissible colorings meet this sparsity test.
