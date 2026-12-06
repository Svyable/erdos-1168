# Weaker hypotheses for Erdős 1168 — research ledger, 2026-12-06

Status: conditional paper arguments and a Lean-checked scheduled guessing implementation; not a ZFC solution, not a priority claim. The independent Challenge and Comparator targets are unchanged.

Let lambda = aleph_omega and kappa = lambda^+. Write N(kappa) for kappa ↛ (kappa,(3)_omega)^2, where color zero is forbidden on a kappa-sized homogeneous set and each positive color is triangle-free.

## 1. Prior art and verification boundary

* [Garti–Hayut–Shelah, arXiv:2502.16625v2, 25 June 2026](https://arxiv.org/abs/2502.16625v2), Theorem 0.1 and introduction: local power equality is classical (EHR65 / EHMR84), the large-continuum case is classical, and ZFC remains open. Sections 1–2 establish consistency without SCH, not a uniform theorem. Theorem 3.3 derives N from full-sized stick. Printed pp. 20–22 explicitly identify the variable requirement-size issue and ask about smaller guessing sets; consistency of full-sized stick with failure of SCH at a strong-limit singular remains unresolved there.
* [July 29, 2026 working report](https://erdosproblemaday.com/report/1168), §§4–8: first-difference binary witness, full-product obstruction above continuum, correction of Theorem 2.2's indexing defect, free-cover equivalence. Do not claim these as discoveries. Verified against arXiv v2 pp. 10–11: use the first differing coordinate itself, not its successor; final cardinal bounds should refer to lambda^+.
* [Hajnal–Máté, Set mappings, partitions, and chromatic numbers (1975)](https://www.sciencedirect.com/science/article/pii/S0049237X08719566), cited in GHS Lemma 3.2; EHMR84 Lemma 20.3. The free-transversal sufficiency is classical. Full historical chapter and EHMR84 proof not accessed.
* [Chen–Garti–Weinert, Cardinal characteristics of the continuum and partitions](https://doi.org/10.1007/s11856-019-1942-y), §5 [preprint](https://www.yorku.ca/chenwb37/papers/s%26pu.pdf): Luzin properties and negative partitions, with first-difference coloring; relevant prior art, different target.
* [Towers in filters, cardinal invariants, and Luzin type families](https://www.researchgate.net/publication/303268709_TOWERS_IN_FILTERS_CARDINAL_INVARIANTS_AND_LUZIN_TYPE_FAMILIES), Definition 6.1 and ensuing discussion: generalized Luzin diagonal constructions are known. The cofinality/covering-number method below is an application, not a claim to invent it.
* [Komjáth's survey, 2025](https://www.cambridge.org/core/journals/bulletin-of-symbolic-logic/article/abs/erdoshajnal-problem-list/9FBE6099BE9441516445D0B95F4B1208); full text unavailable in this review. [Qvist Lean GCH proof](https://github.com/lefttosolve2/open-math-agents/pull/3357), merged Nov 27, 2026. Earlier formalization priority for GCH already lost.
* Searches for singular-cardinal stick weakenings, chromatic slaloms, tree-Luzin negative partitions, and citations of 2502.16625 did not locate the exact scheduled guessing or tree-slalom criteria below. A search miss is not priority evidence. No exhaustive MathSciNet/Zentralblatt or historical monograph review performed.

## 2. Scheduled small guessing (paper proof and Lean implementation)

Choose families G(beta,n) of subsets of beta, for beta<kappa, n<omega, satisfying

1. |G(beta,n)| <= aleph_n;
2. |S| > aleph_(n+1) for S in G(beta,n);
3. every A of size kappa contains beta in A and S in some G(beta,n) with S subset A.

Then N(kappa).

Proof: recursively choose R(beta,n) subset beta of size at most aleph_n, free for the previous row mappings at color n, meeting every member of G(beta,n). The existing free-transversal lemma applies since previous rows have size <=aleph_n, the family has <=aleph_n members, and each member has size >aleph_(n+1). Color alpha<beta with the least n+1 such that alpha belongs to R(beta,n), otherwise zero. Freeness prohibits a positive monochromatic triangle; (3) produces a positive pair in A.

Full-sized stick implies this criterion: enumerate a stick family by kappa; at beta schedule previously indexed sets contained in beta (at most lambda many); split into countably many increasing cardinal budgets. Each set has size lambda, so every budget works. Every A contains one such set, and a later beta in A is above its index and supremum. No global enumeration of full-sized sets is required in the new criterion itself; only one local successful guess. We have an implication from full stick, not a separating model. It is not yet known whether the existential scheduled principle is strictly weaker in ZFC consistency strength or logical implication.

Smaller requirements are genuinely allowed in the data: replace any individual set in a given bucket by a subset of size aleph_(n+2). This maintains its size bound and all existing successful containment guesses. Thus if ordinary stick holds, there is a covering schedule ALL of whose sets have strictly smaller size than lambda. This does not imply ordinary smaller stick alone yields a schedule; it retains the multiplicity requirement.

Lean: Erdos1218/ScheduledStick.lean isolates this theorem and the implication from full stick. The schedule construction, implication from full stick, and trimming declarations passed the [PR #7 Lean and axiom audit](https://github.com/Svyable/erdos-1168/actions/runs/47695522706) at `73d22baa76fe5cc7767588b306b1e737816c6f4c`, with only `propext`, `Classical.choice`, and `Quot.sound`. Existing Comparator targets also passed; the new schedule declarations are not independent Comparator targets. No new Challenge target.

## 3. Necessary obstruction: uniform small budgets cannot work

For any graph on kappa with an ordering of type kappa, suppose each vertex has at most mu earlier neighbors for a fixed infinite mu<lambda. Greedily color its vertices properly by mu^+ colors: at every step at most mu colors are forbidden. Since mu^+<kappa and kappa is regular, some color class has size kappa. No such graph can witness N.

Stronger: for any witness and any A of size kappa, all but <=lambda vertices beta in A must have exactly lambda earlier positive neighbors in A. Otherwise the set of vertices with fewer than lambda earlier positive neighbors has size kappa; by regularity one of the countably many uniform bounds aleph_n holds on kappa many of them. The induced graph on those vertices admits the preceding greedy coloring, contradiction. Earlier degree is at most lambda automatically. This is a necessary condition, not a new sufficient hypothesis.

Consequently a covering schedule in §2 cannot use only requirements of some uniformly bounded size mu<lambda: all nonempty buckets then have n bounded (by (2)); selecting a representative from each due set yields a graph of uniformly bounded earlier degree, which must have a kappa-sized independent set, contradicting (3). This rules out a direct fixed-size-stick improvement with those local budgets, not all uses of smaller stick.

## 4. Tree-Luzin route, without filters or a bound on prefix counts

Fix triangle-free graphs G_n on nonempty alphabets X_n, and infinite cardinals mu_n<lambda increasing to lambda, with chi(G_n)>mu_n. Let P be the product of the X_n. At a finite prefix s of length n, a chromatic slalom H assigns a subset H(s) of X_n covered by at most mu_n independent sets in G_n (equivalently, its induced graph is mu_n-colorable). This local smallness is not a cardinal bound.

For a slalom H let E(H) consist of x in P with x(n) in H(x restricted to n) for all sufficiently large n. Define the ideal J generated by these sets under subsets and finite unions. In fact finite unions are contained in E(H_union), since finite unions of mu_n-colorable sets are mu_n-colorable for infinite mu_n. Every singleton belongs to J.

### Diagonal lemma

Any family of <=lambda slaloms has an eventual nodewise upper bound which is a slalom. Enumerate its members and partition the index set into an increasing sequence J_n with |J_n|<=mu_n. At every prefix s of length n set H(s)= union_{i in J_n} H_i(s). The union is mu_n-colorable since mu_n*mu_n=mu_n. Thus H_i(s) subset H(s) at all sufficiently large levels, uniformly in s, for each i. As chi(G_n)>mu_n, choose a branch x recursively outside H(x|n) at each level. Then x is not in any E(H_i). This also shows J is proper, is closed under <=lambda unions, and cannot cover P with <=lambda members.

### Sufficient condition

Suppose cof(J)<=kappa, i.e. there is a family (E(H_alpha): alpha<kappa) cofinal for containment in J (repetitions allowed). Construct distinct rows x_alpha by recursion: avoid all E(H_beta) for beta<=alpha and the previously chosen singletons. There are <=lambda such sets at each stage; diagonal lemma supplies a new row. Then every member of J meets the resulting row set L in fewer than kappa elements.

For distinct rows x,y use the first difference n, and give color n+1 if x(n),y(n) are adjacent in G_n; otherwise zero. A monochromatic positive triangle would give three distinct values adjacent pairwise in G_n, impossible.

If A subset L is zero-homogeneous, define H_A(s) as the set of all immediate successors at prefix s realized by rows of A. Every H_A(s) is independent: two different successors have first difference at n, so an edge would contradict zero-homogeneity. Hence A subset E(H_A) in J and |A|<kappa. This proves N(kappa).

More generally, for this fixed first-difference coloring the exact requirement on L is small intersection with every independent-successor tree body. A J-Luzin set is sufficient, not necessary in general. The stronger GHS filter-tail setup yields small intersections with independent-successor trees by their completeness/prefix-count proof. Our criterion does not assume filters, tcf, local cardinal-power identities or prefix-count bounds, but has a separate global cofinality assumption. No proof yet of model separation from full stick, SCH, or the GHS existential hypothesis. Do not advertise as an unconditional improvement.

### Local input is available in ZFC under strong limit

For infinite mu, use the shift graph on increasing pairs (a,b) from an ordinal of cardinality >2^mu, joining (a,b) with (b,c) for a<b<c, symmetrically. It is triangle-free (in any triangle the edge between two vertices with least and greatest first coordinates would require their endpoints to match, inconsistent with the middle vertex). If it were mu-colorable, assign each b the set of colors on incoming pairs (a,b). For a<b, the color of (a,b) belongs to the set at b and not to the set at a, since it is adjacent to every incoming pair at a. Thus there would be >2^mu distinct subsets of mu, contradiction. For strong-limit lambda choose these graphs with size <lambda and mu_n cofinal in lambda. No local GCH assumption is needed.

All slaloms can be coded by subsets of a set of size lambda (countably many levels of finite products of alphabets of size <lambda). Hence cof(J)<=2^lambda. Under SCH this suffices, recovering a known case. When 2^lambda>kappa the actual open research task is cof(J)=kappa or directly a kappa-sized tree-Luzin set. The diagonal lemma gives cof(J)>=kappa, not the missing upper bound. A strict weakening in a concrete SCH-failure model is unestablished.

### Ordinary ordinal scales are insufficient as a black-box guarantee

For any regular infinite coordinate cardinal, any triangle-free graph on that many vertices has an independent subset of full size by Erdős–Dushnik–Miller, hence an unbounded subset in an initial ordinal labeling. If an ordinal scale exists in the product, coordinatewise increasing cofinal enumerations into these independent sets map it to another increasing cofinal scale with all global first-difference edges zero. This does not show no useful scale can exist; it shows that mere tcf/scalehood of the chosen rows cannot guarantee the desired first-difference witness.

## 5. Additional research record

The [PR #7 discussion](https://github.com/Svyable/erdos-1168/pull/7#issuecomment-7464017824) records three further paper-level observations: classical shift graphs as local input (including smaller induced-subgraph colorability), strict weakening of the filter-tail condition **for fixed row data**, not separation of existential principles, and reduction of tree slaloms to coordinatewise chromatic slaloms when the prefix cardinal fits the local budget. The remaining cofinality upper bound under SCH failure is unproved. See the linked discussion for arguments and references; no new Lean declarations or priority are asserted for these observations.

## 6. Next gates

- Schedule construction and small-set trimming are kernel-checked at the cited revision. Formalize the necessary degree obstruction as an independent Lean declaration.
- Formalize the abstract tree-slalom diagonal lemma separately from any cardinal cofinality assumption; keep the construction of shift graphs explicit and audit existing Mathlib graph lemmas.
- Seek actual cofinality bounds for this ideal under SCH failure or an explicit construction of a suitable tree-Luzin family; compare slalom localization and generalized Lusin literature before claiming priority.
- Search for consistency/separation of scheduled guessing from full stick, especially small-stick or covering-matrix principles with local multiplicity control.
- Do not change Palomar submission or upstream problem status until a checked new theorem and its precise provenance are available.

## Follow-up reduction

See [coordinate collision and cut localization](COORDINATE-COLLISION.md) for a weaker fixed-row coloring criterion, an exact cut/partial-function reformulation for shift graphs, and a conditional PCF lower bound on chromatic-box cofinality. These are research candidates, not a resolution of 1168.
