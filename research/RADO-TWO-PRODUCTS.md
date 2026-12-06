# The two-product reduction and the first PCF generator

2026-12-06. Paper arguments and candidate Lean formalization. No unconditional
solution, no priority claim, and no assertion that the forcing result has
been independently verified.

## 1. Replace shift graphs by the classical Erdős–Rado graph

Erdős and Rado, [A construction of graphs without triangles having
pre-assigned order and chromatic number](https://www.renyi.hu/~p_erdos/1960-01.pdf),
JLMS 35 (1960), 445–448, prove in ZFC that every infinite cardinal θ is the
order and chromatic number of a triangle-free graph. Read the statement
on p.445 and Lemmas 4–5 on pp.447–448. Do not claim the construction as new.

For regular infinite θ the graph can be taken on θ³. For triples a,b,
put a directed edge from a to b when
    a₀ < b₀, a₁ < b₀ < a₂ < b₁.
Make the relation symmetric. This is the increasing-first-coordinate
version of their triple construction. Any directed triangle sorted by
the first coordinates would give a₂ < b₁ < c₀ < a₂. Thus it is triangle-free.
For a coloring into μ<θ colors, choose cofinally repeated colors in the
third-coordinate fibers, then in second-coordinate fibers, then in
first-coordinate fibers. One color has a full cofinal branching system.
Pick a₀<a₁<b₀<a₂<b₁<b₂ in these fibers. The two triples are joined and
have that color. This proves χ=θ using regularity and elementary cardinal
arithmetic. It is a modern cofinal-fiber proof of the classical result.

This also simplifies the local filter input of Garti–Hayut–Shelah
(https://arxiv.org/html/2502.16625v2), Claim 2.1:
for regular infinite θ and regular infinite χ≤θ, the ideal of sets whose
induced graph is <χ-colorable is proper and χ-complete, contains every
independent set, and contains all sets of size <χ. To include all bounded
sets when χ<θ, allow removing a set of size <θ before checking
<χ-colorability. Properness follows because a <θ-sized removed set
cannot reduce χ(G)=θ to <χ. Closure under <χ unions uses regularity
of χ and θ. This needs neither θ^{<χ}=θ nor the strict inequality χ<θ.
The paper's subsequent forcing-preservation arguments are separate;
this observation concerns Claim 2.1 as a ZFC local statement only.

## 2. Direct weak independent-set slalom criterion

Let λ=aleph_omega and κ=λ^+. Choose μ_n≥aleph_n, with μ_n<λ, and
let θ_n=μ_n^+. Let G_n be the above triple graph on θ_n³, of cardinality
θ_n and chromatic number θ_n.

Suppose a κ-sized family of width-μ_n slaloms of subsets of G_n captures
every sequence of independent sets infinitely often. Entries that are
not independent may be discarded.

Index the slaloms by κ. At row α, enumerate the earlier slaloms in λ
slots. At n activate the first aleph_n slots, and take the union of all
their independent entries at n. There are ≤μ_n independent sets in this
union, so it is not the full vertex set. Select row x_α(n) outside it.

Use least adjacency: color pair αβ by n+1 if n is the least coordinate
with adjacent local values, otherwise zero. Each positive color is
triangle-free. If A has size κ and is zero-homogeneous, its projection
D_n in every coordinate is independent (the local graphs have no loops).
Select a slalom capturing the sequence D_n infinitely often. Take α∈A
above its index. For sufficiently large n that slalom is active at α,
so a hit beyond that point contradicts x_α(n)∈D_n.

No local cardinal arithmetic, row injectivity, prefix count, filters,
tree structure or power-set cofinality is used in this transfer.

## 3. The two-product theorem

Assume μ_n≥aleph_n and μ_n<λ and
    2^{μ_n^+}=μ_n^{++},
    d(∏ μ_n^+,≤*) ≤ κ,
    d(∏ μ_n^{++},≤*) ≤ κ.
Here d is least size of an eventually dominating family. A strict
bound convention is equivalent on products of infinite initial ordinals.

By the finite-successor localization criterion (PR #9), the two
dominating families give a width-μ_n eventual slalom cover of the
product of μ_n^{++}. Since the powerset of the triple graph has
size 2^{θ_n}=μ_n^{++}, transport this cover by injections.
It captures all sequences of independent sets, so §2 proves N(κ).

Compared with the previous shift-graph route, only two consecutive
regular successor products and GCH at μ_n^+ are needed. In particular
GCH at μ_n is no longer required. The local graph existence itself is
unconditional. The finite-successor criterion and final composition
with this file must pass CI and independent comparison before claiming
a fully verified two-product theorem.

## 4. Exact remaining PCF condition under GCH below λ

Take A={aleph_m: 2≤m<ω}, a progressive set of regular cardinals.
Set κ=aleph_(ω+1). By classical PCF theory there is a generator B_κ
for J_{≤κ}[A] over J_{<κ}[A]. The latter ideal is precisely Fin:
every infinite subset is unbounded in λ and every nonprincipal
ultraproduct on it has cofinality ≥κ, by the elementary diagonal
bound on ≤λ functions (enumerate in λ slots, bound first aleph_n
functions at coordinate n). Principal ultrafilters have cofinalities
below κ. Thus J_{≤κ}[A]=Fin+B_κ.

For a cofinal subset C⊆A, a κ-sized eventual dominating family on
∏C exists iff C∈J_{≤κ}[A]. Forward: it is cofinal in every
nonprincipal ultraproduct, while principal cofinalities are below κ.
Reverse: C⊆*B_κ. The generator carries a κ-scale modulo J_{<κ}=Fin;
restrict its functions and disregard finitely many exceptional coordinates.
Alternatively use the PCF theorem cof(∏C)=max pcf(C).

Consequently, under GCH below λ, the existence of a cofinal sequence
of finite-index μ_n satisfying both product bounds in §3 is equivalent
to B_κ containing infinitely many adjacent pairs
    {aleph_m, aleph_(m+1)}.
Forward: both successor sequences lie almost entirely in B_κ,
so all but finitely many of their pairs lie inside. Reverse: enumerate
an increasing sequence of such pairs (discard finitely many and choose
a sparse sequence if necessary); let μ_n be their predecessor.
Both products restrict the same generator scale, and μ_n≥aleph_n
after indexing. The condition is invariant under changing B_κ modulo
finite sets.

This is a precise remaining structural question in PCF theory, not
the claim that PCF guarantees adjacent pairs. A classical scale gives
an infinite generator but does not by itself guarantee even one
adjacent pair, let alone infinitely many. If B_κ has only finitely many
adjacent pairs the present two-product strategy under GCH below λ fails.
This does NOT give a positive arrow or refute other 1168 constructions.

For earlier three-product strategy the corresponding condition is
infinitely many three-consecutive-cardinal runs. The new reduction
removes one required level of adjacency.

References: Jech, Set Theory, Ch.24,
https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/24-the_singular_cardinal_problem.pdf
and Shelah, The pcf-theorem revisited, https://arxiv.org/abs/math/9502233.
The PCF generator/scale statements are external classical theorems, not
Lean axioms or new research claims. The adjacent-pair reformulation
was not identified in the targeted literature review; priority unknown.

## 5. Limitation of reducing to only one product via a local ideal

Let θ=μ^+ with μ infinite. For ANY triangle-free graph of order θ
and chromatic number θ, the proper ideal I of μ-colorable subsets
has cofinality >θ. Otherwise enumerate a cofinal base in θ steps.
At stage α choose a new vertex outside the union of the ≤μ earlier
base sets and previously chosen singletons (I is closed under ≤μ
unions). This gives a θ-sized vertex set meeting every I-member in
<θ vertices. Erdős–Dushnik–Miller gives a θ-sized independent subset
of any θ-sized vertex set of a triangle-free graph, contradiction.
Thus under GCH at θ the cofinality is exactly θ^+.
This rules out a θ-sized local cofinal base for this particular
ideal method, not a direct one-product row construction.

## 6. Forcing application

In GHS Appendix Lemma 4.10, take h(ρ)=ρ^{+4}, not +5, on the
relevant ground-model inaccessibles, and use the two functions
g_1(ρ)=ρ^{+3}, g_2(ρ)=ρ^{+4}. These satisfy the stated >ρ^{++}
bound and preserved-regularity condition in the collapse interval.
If the appendix's preservation and tcf conclusions hold together
as stated with this h, set μ_n=ρ_n^{++}, discarding finitely many
coordinates as needed. Then §3 applies with GCH below λ, λ=aleph_omega,
and 2^λ≥λ^{++}. The starting extender assumption is the same as
the appendix, rather than the supercompact preparation of Section 2.
This strengthens the prior paper-level consistency derivation
in GAPPED-SCH-FAILURE.md; it does not establish optimal consistency
strength or constitute a new forcing proof.

Do not conflate the appendix's stated theorem with a verified
implementation. Independent specialist audit of the forcing inputs
remains necessary. No claimed resolution of Question 2.9's exact
consistency strength.

## Verification

RadoReduction.lean proves the triple graph's combinatorial chromatic
bound, independent-set union avoidance, and the complete weak
independent-set slalom transfer at aleph_omega successor (candidate CI).
The PCF generator equivalence, finite-localization composition,
local ideal cofinality and forcing application are paper arguments.
No new Challenge/Comparator targets or registry claims yet.
