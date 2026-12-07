# Gapless localization: an SCH obstruction

2026-12-06. Paper proof of the exact cardinal identity below; Lean
formalization of the abstract transfer lemma is a candidate, not a
formal proof of the PCF theorem. No novelty or unconditional 1168 claim.

## Main result

Let λ=aleph_omega be strong limit. Let μ_n and b_n be increasing
infinite cardinals below λ, μ_n cofinal in λ, μ_n<b_n and
μ_(n+1)≤b_n. Define d_loc as in SHIFT-LOCALIZATION.md.

Then d_loc(b,μ)=2^λ.

Proof: let A be the set of regular cardinals aleph_m for sufficiently
large finite m (discard those ≤ μ_0). Assign each r∈A to the least n
with r≤b_n. If n>0, r>b_(n-1)≥μ_n; if n=0, r>μ_0. Each assigned
block F_n is finite, because b_n<aleph_omega. The assignment q tends
to infinity as m→infinity. Empty blocks cause no difficulty.

For each n choose an injection e_n: ∏_{r∈F_n}r → b_n. This exists
since a nonempty finite product of infinite cardinals ≤b_n has size
≤b_n, and an empty product has size 1. Extend its inverse to a
decoder on b_n by assigning arbitrary default values off the range.

For every width-μ slalom S define g_S(r) to be an upper bound below r
of the r-projection of the decoded set S(q(r)). The projection has
size at most μ_(q(r))<r=cf(r). An empty projection can be bounded by 0.

Given any f∈∏A, encode its blocks into x∈∏b_n. If S localizes x,
then f(r)≤g_S(r) for all but finitely many r, since only finitely
many r are assigned to any finite set of blocks. Thus the family of
all g_S is eventually dominating in ∏A.

By Shelah's PCF theorem (Jech, Set Theory, Theorem 24.18, p.466,
https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/24-the_singular_cardinal_problem.pdf),
max pcf({aleph_m:m<omega})=2^λ. A nonprincipal ultrafilter witnesses
this maximum: no principal ultrafilter can give a cofinality above λ.
Discarding finitely many regulars preserves the corresponding
ultraproduct. An eventual dominating family in ∏A maps to a cofinal
family in that ultraproduct, so must have size at least 2^λ.

The upper bound follows by singleton slaloms. Indeed |∏b_n|≤λ^ω
≤(2^λ)^ω=2^λ. This proves the identity.

The proof only needs that the intervals (μ_n,b_n] cover a tail of the
regular alephs with finite fibers and a block assignment tending to
infinity. The displayed gapless inequalities are a convenient sufficient
condition, not a necessary condition.

## Compatibility with the earlier exact shift-graph reduction

At each step of the construction of SHIFT-LOCALIZATION.md, take
μ_{n+1}≥θ_n at a strict power jump below b_n=2^θ_n. Such a jump exists:
if there were none from θ_n through the finite-index aleph immediately
preceding b_n, then 2^b_n=2^θ_n=b_n, contradicting Cantor. Choose the
first such μ. This yields μ_{n+1}<b_n while satisfying the prefix bound.
Set τ_{n+1}=μ_{n+1}^+, θ_{n+1}=(2^τ_{n+1})^+, and
b_{n+1}=2^θ_{n+1}. All are below λ by strong limit and the sequence
increases strictly. Thus gapless parameters are available without SCH.

For this natural subclass of the previous construction, the earlier
paper identity cof(J)=d_loc combines with this note to give cof(J)=2^λ.
The route cof(J)=λ^+ is exactly SCH for these choices, not a weaker
hypothesis. Do not claim it is impossible for all gapped sequences.

## Prior art and next steps

- Shelah, Sh:620, Fact 4.9 and Claim 4.11,
  https://arxiv.org/abs/math/9804156 : scales and products of bounded
  ideals. This is direct prior art for product domination and ideal
  sequences; our transfer uses elementary block coding. The identity
  as applied to the particular chromatic slalom base remains a
  priority-unverified synthesis, not a discovery of PCF.
- Jech, Set Theory, Theorem 24.18 (Shelah) supplies the deep input.
  It is NOT established in Lean here.
- Garti–Hayut–Shelah, https://arxiv.org/abs/2502.16625v2,
  Theorem 2.2 and Claims 2.8–2.9: use a directly constructed tail
  avoidance family in a forcing extension, not a small cofinal base
  for all chromatic null boxes. Therefore the present obstruction
  does not contradict their consistency result.
- Cardona et al., https://arxiv.org/abs/2406.19901, develops slalom
  invariants for countable alphabets. It does not by itself supply
  this mixed-cardinal identity.
- Fuchino–Shelah–Soukup, https://arxiv.org/abs/math/9804153, studies
  variants of stick at omega_1. A separation at aleph_(omega+1) is
  not established by those results.
- Sh:513, https://arxiv.org/abs/math/9807177, connects high pp with
  infinite free subsets. Its free-set results have different
  quantifiers from our scheduled guessing property.

Stop trying to force a small slalom cover for gapless parameters.
Separate two future tasks: (1) seek gapped parameters whose localization
number can be λ^+ without SCH (the transfer need not apply); (2) construct
a λ^+-sized family meeting each independent-successor tree in <λ^+
rows directly, without needing a cofinal base of small cardinality.
The latter is the actual weaker sufficient condition, and does not
require proving any ideal cofinality bound.

Formalization: SlalomTransfer.lean isolates the abstract block-code
transfer from the PCF input. The independent cardinal specialization
and the exact chromatic cofinality equality are still paper-level.
No Challenge or registry metadata is changed.
