# Scheduled diagonal obstruction for filter localization

Status: Lean candidate; exact-head verification pending. This is an abstract
version of the unbounded-depth diagonal example in PR #30, independent of its
variable-depth proof. No novelty or resolution of Erdős 1168 is claimed.

Let I be an arbitrary index type, F a filter, X_i an arbitrary alphabet,
μ_i a width, and K a label set. Suppose there are sets E_i⊆K such that

    |E_i|·μ_i < |X_i| for every i,
    for every k∈K, k∈E_i eventually along F.

For any proposed slalom family (S_a) indexed by A injecting into K, define
U_i as the union of S_a(i) over the labels active in E_i. The size of U_i
is at most |E_i|·μ_i, so choose f(i) outside U_i. For each a, its label
is eventually active, hence f eventually avoids S_a. This is stronger
than merely finding a row not eventually captured. For a nontrivial filter
it precludes a cover of size ≤κ whenever |K|≥κ. The same argument excludes
domination if strict initial segments of each alphabet have size ≤μ_i.

## Singular-limit instance (paper specialization)

For I=ω, cofinite F, K the initial ordinal ℵ_ω, E_n the initial
segment ℵ_n, X_n the initial ordinal ℵ_(n+1), and μ_n=ℵ₀, the two schedule
conditions hold: ℵ_n·ℵ₀=ℵ_n<ℵ_(n+1), and every fixed label below ℵ_ω is
eventually active. Thus a cover of size ≤ℵ_ω is impossible. The abstract
schedule theorem is the formal target of this PR; this particular ordinal
specialization and the contrasting truncation upper bounds are not separate
Lean declarations. For the latter see the paper note in PR #30.

More generally any increasing exhaustion of a label set along the filter,
with total active width below each alphabet, gives such an obstruction.
No regularity or successor assumption on X_i is used in the localization
result. The domination corollary needs its explicit initial-segment bound.
This supplies a lower-bound mechanism rather than a general classification:
the absence of a schedule has not been shown sufficient for localization.

## Verification

Three theorem targets, four definition targets, exact axiom audit,
Mathlib-only independent Challenge and three-kernel Comparator replay.
No new dependencies. Earlier filter theorem CI:
https://github.com/Svyable/erdos-1168/actions/runs/47744263121 .
No local execution, external submission, or priority review in this PR.
The underlying union/diagonal argument is elementary and should be compared
with existing slalom and relational-invariant literature before any
publication claim.
