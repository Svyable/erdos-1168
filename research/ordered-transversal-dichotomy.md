# A directional dichotomy for independent transversals

**Scope:** an elementary ZFC classification of uniform lower bounds in a
local graph/list-selection problem. Not a solution to Erdős 1168 or 1218;
not a claim of mathematical priority.

Let μ be infinite. Consider all well-ordered families (W_i) of pairwise
disjoint vertex blocks, with at most μ blocks. Each block has size at
least κ. A natural-number coloring of unordered pairs declares color zero
forbidden. Seek an injective choice of one vertex per block with no
forbidden cross-pair.

| Bound on zero-neighbors in another block | Exact sufficient lower bound |
| --- | --- |
| Only from later vertices into earlier blocks | μ⁺⁺ |
| In both directions for each pair of distinct blocks | μ⁺ |

The first assertion generalizes the countable result to every well-ordered
index family of size at most μ. Sufficiency is the existing free-transversal
lemma applied to the union of backward neighborhoods (size ≤ μ). Necessity
already occurs for countably many blocks: each is a copy of μ⁺, and a positive
edge from an earlier to a later block requires a strict descent in ordinal
height. Each earlier zero-neighborhood is an initial segment of size ≤ μ.

For the two-sided assertion, choose in increasing index order by well-founded
recursion. At each step the union of the zero-neighborhoods in the current
block of all previously selected vertices has size at most μ·μ = μ. If the
block size exceeds μ, a vertex outside that union exists. Pairwise disjointness
gives injectivity. Conversely, for κ ≤ μ, take countably many disjoint copies
of the initial ordinal of μ and the constant-zero coloring. Each forbidden
neighborhood has size μ, and even two blocks cannot be joined by a positive
edge. No assumptions on regularity of μ, GCH, or triangle-free colors are
needed. The cardinal bound on the number of blocks is essential to this
argument; no assertion is made about larger index families.

The exact statements in Challenge are deliberately independent of the
implementation. The two theorems describe universal guarantees, not the
minimum block size in each individual graph.

## Relation to existing mathematics

The relevant classical background is the set-mapping/free-set literature:
Erdős, Hajnal, Máté and Rado, *Combinatorial Set Theory: Partition Relations
for Cardinals*, chapter on set mappings (https://www.cambridge.org/core/books/abs/set-theory/set-mappings/67DC7A6759724640AF8D73ABA75C93F4).
The classical free-set theorem is not itself a prescribed-block transversal
statement. The backward sufficient condition here is already proved in this
repository; credit the earlier free-transversal argument in
https://github.com/lefttosolve2/open-math-agents/pull/3357.
The ordinal witness is from PR #5, the countable exact threshold from PR #6.
The two-sided argument is direct greedy selection. Further literature review
is needed before making any claim of novelty.

## Independent verification

The new candidate module is Erdos1218/OrderedTransversalThreshold.lean.
The full Comparator now targets the two new equivalences and the shared
predicate, in addition to all existing targets. A named axiom audit includes
the direct greedy selection theorem. The candidate has not yet been verified
by CI; no registry or upstream submission is implied.
