# Masked stick extraction and the large nonedge rectangle obstruction

2026-12-08. AI-assisted paper argument and Lean candidates. No claim
of mathematical priority or unconditional resolution of Erdős 1168.

Write λ=ℵω and κ=λ⁺. Let G be any graph on κ. Unlike the host
theorem in PR #65, this argument does not assume 2^λ=κ, but it
uses ordinary stick at λ and an extra structural condition on G.
For clarity, stick is a family F⊆[κ]^λ of size at most κ such
that every κ-sized subset of κ contains some S∈F.

## 1. The catalogue version of the masked construction

Index F by κ and use exactly the masked free-transversal
construction of HOST-GRAPH-EXTRACTION.md. At vertex β consider
S∈F that is indexed below β and contained in β. Put these due
requirements into increasing buckets of size at most ℵ_n.
For bucket n take independent transversals of the masks
S∩N_G(β) whenever their cardinality exceeds ℵ_(n+1).
Each chosen point is a host neighbor. Least positive color
and free transversals ensure no positive monochromatic triangle.

For any S∈F contained in a full-sized zero set A of the extracted
coloring, every sufficiently late β∈A satisfies

    |N_G(β)∩S| < λ.                                  (1)

Indeed, beyond sup S and the index of S, it is due, and some
bucket contains it. If its host mask had size λ, it would have
a selected point, forming a positive edge inside A.

This is a statement about the actual constructed coloring,
not merely a sufficient condition on an arbitrary catalogue.
It holds simultaneously for all contained catalogue members;
the cutoff may depend on S. The stronger property that all
masks are eventually bounded by the same smaller cardinal is
not claimed. The construction for arbitrary F is refactored
from the already verified full-catalogue module in PR #65.

## 2. Arithmetic-free λ-by-κ zero rectangle lemma

Suppose |S|=λ, |R|=κ and every y∈R has fewer than λ host
neighbors in S. Then there are L⊆S and B⊆R with

    |L|=λ, |B|=κ, and G has no edge between L and B.

Proof. Since cf(λ)=ω and κ is regular, choose an infinite
θ<λ and R'⊆R of size κ so that each y∈R' has at most θ
neighbors in S. Partition S into θ⁺ disjoint sets of size λ
(or use disjoint subsets of that size). Each y has neighbors
in at most θ blocks. Consequently it misses a whole block.
There are only θ⁺≤λ<κ choices of block. Pigeonhole yields
one block L missed by κ many endpoints B. QED.

No strong-limit assumption, power equality, or trace counting
by 2^θ is used. The key is to select a missed block, rather
than enumerate all possible neighbor traces. The argument
works at any infinite singular λ with cf(λ)<κ=λ⁺ by thinning
to a common bound θ and choosing θ⁺≤λ. In the main case
the finite-aleph sequence supplies the uniform bound.

## 3. Host extraction under ordinary stick

**Theorem.** Assume stick at λ. For each graph G on κ there is
a countably edge-colored spanning subgraph H of G, with no
positive monochromatic triangle, such that for every κ-sized
independent set A of H, and every S∈F contained in A, there
are L⊆S and B⊆A with

    |L|=λ, |B|=κ, sup L<min B,
    G has no edge between L and B.

Use (1), trim A above the bound and index of S, and apply §2.
Since S is bounded in κ and the right set is a tail of A,
the sides are ordinally separated.

In particular, if G has no ordered all-nonedge λ-by-κ
rectangle, H witnesses the negative arrow. This is a new
conditional host extraction theorem beyond the full local
power equality, not a proof that the hypotheses are strictly
weaker as consistency assumptions. Complete graphs satisfy
the rectangle restriction; the resulting ordinary stick
negative arrow is precisely the known GHS theorem. The
additional content is preservation of the prescribed host
support and a description of every failure of that extraction.

The global exclusion of rectangles can be weakened: it
suffices that every κ-sized A has a κ-sized subset A' whose
induced host has no ordered all-nonedge λ-by-κ rectangle.
Otherwise a zero set of H would contain such A', and
applying the theorem to A' contradicts the exclusion.

The same construction works for any indexed catalogue
with the needed coverage, without assuming that the
catalogue is a stick family. In particular the full
catalogue and the large-neighbor pool from PR #65 give
the previous local-power-equality extraction theorem.

## 4. Iteration and a stronger failure test

If A is a κ-sized zero set of H, every κ-sized subset of A
is also zero. Recursively pick a stick set inside the current
full-sized region and apply §3. This produces pairwise
disjoint ordinally separated L_n⊆A of size λ, n<ω, with
no host edges between distinct blocks. At each finite stage
the right side remains full-sized and is the next region.
There is no claim that the countable intersection of these
regions is full-sized or nonempty.

Thus a sufficient host hypothesis is the exclusion, on every
full-sized region after possible thinning, of an ordered
countable complete multipartite nonedge configuration with
λ vertices in each block. This is potentially weaker than
excluding a single λ-by-κ rectangle. A separate special
case: if the host has no infinite independent set, choosing
one vertex from each block would already be impossible.
No strict separation between these sufficient hypotheses
at the target cardinal is asserted.

There is also a dual description of a failed extraction.
Build the same masked coloring H' on the complement host,
using the same catalogue. For every κ-sized B⊆A choose a
stick S⊆B. By (1) every late β∈B has λ NONneighbors in S,
so the complement mask is full and the complement
construction hits B. Hence H' restricted to A is itself a
witness (on complement edges). This does not establish
universal extraction into G: the witness is on the wrong
side of the host. Nor does the existence of one nonedge
rectangle imply that H has a full zero set.

## 5. Forcing and the remaining gap

Under ordinary stick, a κ-cc non-Knaster poset that admits
a κ-sized family of conditions whose compatibility graph
contains no ordinally separated λ-by-κ complete bipartite
subgraph destroys at least one ground-model witness.
Apply §3 to the incompatibility graph and use the generic
membership argument from HOST-GRAPH-EXTRACTION.md §3.
The condition is about the selected family, not the entire
poset, and the poset is assumed κ-cc to preserve κ and its
regularity. No example establishing strict improvement over
the known local-SCH characterization is asserted.

The next concrete gap is whether any host with no full
independent set admits a host-adapted catalogue of at most κ
λ-sets supplying the full mask intersections needed in §1.
The ordinary stick family alone gives the sparse trace
condition (1) when its extraction fails. The block lemma
shows that such a failure has substantial structure, but
does not yet show that it is impossible. The ZFC problem
also still lacks an unconditional source of the stick
catalogue or its host-adapted replacement.

## 6. Verification boundary and sources

The new Lean candidates in HostExtraction.lean are:
extract_of_mask_catalogue, sparse_mask_of_zero,
rectangle_of_disjoint_blocks, zero_rectangle_of_small_traces,
zero_region_has_host_rectangle, and
extract_of_stick_no_zero_rectangle.
The existing extract_of_power_eq theorem is retained with
the same statement and reuses the generalized catalogue.
PR #65 passed its exact-head Lean and Comparator verification
(run 47985998747; all four audited declarations used only
propext, Classical.choice and Quot.sound). That PR became
nonmergeable as main evolved; this branch is based on current
main and carries its result forward with the new generalization.
Fresh CI, including the original theorem, is required here.

The countable block iteration, complement extraction and
forcing application above are paper arguments.
For the source of the ordinary stick negative relation see
Garti–Hayut–Shelah, *On a problem of Erdős and Hajnal*,
Theorem 3.3, https://arxiv.org/abs/2502.16625.
The original EHR proof uses enumeration and free transversals;
see https://doi.org/10.1007/BF01886396. The current work adds
the host mask and missed-block argument. No exhaustive
prior-art review, independent referee review or external
registry submission is claimed.
