# Simultaneous host reflection: one palette, κ many graphs

2026-12-09 UTC. AI-assisted paper proof and Lean candidates in
SimultaneousHost.lean. This extends the masked extraction and
rectangle obstruction on this branch (PR #67). No unconditional
solution or priority claim.

Put λ=ℵω and κ=λ⁺. For a graph G on κ, let I(G) be the collection
of A⊆κ for which every κ-sized B⊆A contains a κ-sized G-independent
subset. A simpler pointwise invariant is whether an individual
region A contains a κ-sized independent set.

## 1. The shared catalogue construction

Fix an indexed catalogue F⊆[κ]^λ, |F|≤κ, and a family of at most
κ host graphs G_i (index by i<κ, pad if necessary). There exists
a coloring c:[κ]²→ω with no positive monochromatic triangle,
with the following simultaneous guarantee:

For every i and every κ-sized A, if A has no positive c-edge
that is also a G_i-edge, then every S∈F with S⊆A has

    |S∩N_{G_i}(β)| < λ

for all sufficiently late β∈A. The threshold can depend on
i and S. In particular there is a λ-by-κ ordered all-nonedge
G_i rectangle L×R with L⊆S and R⊆A.

Construction: at β the due pairs (i,S) have i<β,
index(S)<β, and S⊆β. Their number is at most λ·λ=λ.
Assign them to increasing buckets of size ≤ℵ_n.
In bucket n take the mask S∩N_{G_i}(β) whenever it has
cardinality >ℵ_(n+1). This is a schedule in the sense of
ScheduledStick.lean: the host index is only a tag in the
requirements, NOT a tag in the edge colors. Use the ordinary
free-transversal construction on all the masks together.
The cardinal bound allows κ hosts with exactly the original
countable palette. No separate color family per host is needed.

For a contained S, all sufficiently late β∈A have (i,S) due.
If the mask has cardinality λ, it is active in some bucket
and the selected point is a G_i-neighbor in S⊆A; its edge
to β is positive in c. This contradicts the zero assumption.
The arithmetic-free missed-block argument from
STICK-HOST-RECTANGLES.md then gives the rectangle.

This proof does not require stick, power equality, or any
hypothesis on the hosts. Stick guarantees that every full
region has a contained S.

## 2. Simultaneous hereditary extraction under local SCH

If 2^λ=κ, let F be the full catalogue. For the same coloring c
and EVERY i, define c_i on pairs by keeping c on G_i-edges
and changing every other pair to zero.

Then for every A⊆κ of size κ,

    A has a κ-sized independent subset in G_i
    iff
    A has a κ-sized zero-homogeneous subset in c_i.

The forward implication is immediate by edge deletion.
For the reverse, let B⊆A be κ-sized and zero for c_i.
Suppose B has no κ-sized independent set in G_i.
The large-neighbor-pool lemma from #65 produces D⊆B of
size λ with λ G_i-neighbors in D for every outsider
in B. Since D is a catalogue requirement, §1 gives
a contradiction to the λ-sized mask for every late β∈B.
Thus B has a κ-sized G_i-independent subset.

Each c_i has no positive monochromatic triangle and uses the
same palette as c. In particular if G_i is a host without a
full independent set, c_i witnesses the negative relation.
The shared c need not be supported on an individual host,
and its restrictions c_i are distinct colorings. The theorem
does not claim a single coloring supported on every host,
nor that one forcing destroys all the c_i.

This proves a simultaneous hereditary reflection theorem
for any prescribed family of at most κ hosts. In particular
the entire collection of full-independent-set invariants
I(G_i) is preserved by the corresponding c_i. This is
more than independently extracting a witness from each host:
the extracted colors agree whenever an edge is retained
by several hosts.

Under ordinary stick instead of local SCH, §1 yields the same
hereditary reflection for all prescribed G_i for which every
full region without a full independent subset has a full
subregion containing no ordered λ-by-κ nonedge rectangle.
The structural criterion is the one from #67, now achieved
simultaneously. The exact local-SCH theorem does not require
this rectangle restriction.

## 3. A diagonal obstruction to a universal fixed palette graph

In the residual case 2^ω<κ, no fixed family of at most κ
countably triangle-free edge colorings can serve as a
universal family of host-reflecting graphs.

Precisely, for every nonempty collection (c_i:i∈I) with |I|≤κ
of colorings with no positive monochromatic triangle, there
is a graph G on κ with no κ-sized independent set such that
for every i the host-filtered coloring c_i|G has a κ-sized
zero set.

Proof. Partition κ into |I| disjoint blocks A_i of size κ.
Put all cross-block edges into G. Within A_i put precisely
the zero edges of c_i into G. Any independent set of G
lies within a single A_i, and then all its pairs are positive
in c_i. Such a set cannot have size κ: by the classical
Erdős–Rado theorem (2^ω)^+→(ω₁)^2_ω, a countable coloring of
the complete graph on κ has a monochromatic triangle;
on an all-positive set that triangle would have a positive
color. Thus G is a host. Yet c_i|G vanishes on A_i by
construction. QED.

Consequently a universal family that supplies a host-reflecting
graph for every host must have size at least κ⁺ in the residual
arithmetic regime. Under local SCH such a family exists with
size ≤2^κ by individual extraction, and the construction
in §2 shows that any κ many host constraints can be handled by
one new adaptively constructed palette graph. No exact value
of the universal-family cardinal is asserted.

This also explains why a fixed small stock of previously
constructed candidate colorings cannot replace host-adapted
choice. It is an obstruction to a universality strategy,
not to Erdős 1168 itself.

## 4. The next concrete gap

The joint scheduling argument eliminates the number of
prescribed hosts as an obstruction: κ many host indices and
κ many catalogue entries cost only λ slots at a given vertex.
The only remaining input for this method is the actual
host-sensitive guessing family. One needs to find, for every
full region with no full host-independent subset, a contained
catalogue set with a full mask at a later endpoint, or more
generally a mask large enough for its assigned bucket.

Ordinary stick provides contained catalogue sets but not
necessarily full masks; the rectangle test describes a
failure. The construction does not derive stick in ZFC.
It does not prove that its sufficient input is necessary
for every possible negative coloring.

## Verification and references

Lean candidates: hits_full_pair, sparse_of_hostZero,
rectangle_of_hostZero, simultaneous_extraction_of_power_eq.
The full hereditary equivalence and diagonal obstruction
above are paper arguments. The exact-head #65 host extraction
was previously certified, but #67 and the shared schedule
need their own CI verification. No new axioms or admitted
lemmas are intended. No claim of historical novelty or external
submission.

Classical background: Erdős–Hajnal–Rado, *Partition relations
for cardinal numbers*, https://doi.org/10.1007/BF01886396;
Erdős–Rado, *A partition calculus in set theory* (1956),
https://doi.org/10.1090/S0002-9947-1956-0081864-7;
Garti–Hayut–Shelah, *On a problem of Erdős and Hajnal*,
https://arxiv.org/abs/2502.16625.
