# Claim R in Lean: tree products of local witnesses

AI-assisted research, 2026-12-07. This is a conditional sufficient condition. It is not a
solution of Erdős 1168 and claims no priority. The argument is the standard
"colour by the first difference" tree-product shape.

Paper source: `research/GENERIC-TREE-OMEGA2.md` §4 on branch `research/residual-case-audit`
(draft PR #20).

## Statement (Lean: `Erdos1168.ClaimR.claimR`)

Suppose `2^ℵ₀ < ℵ_ω`, `m ≥ 1`, and `ℵ_n ↛ (ℵ_m, (3)_ω)²` for every `n` in an infinite set
`N ⊆ ℕ`. Then `ℵ_{ω+1} ↛ (ℵ_{ω+1}, (3)_ω)²`, i.e. `¬ CardinalCountableColorRamsey ℵ_(ω+1)`.

`κ ↛ (μ, (3)_ω)²` is `LocalWitness κ μ`: there is a colouring `Sym2 κ.ord.ToType → ℕ` with no
positive monochromatic triangle whose `0`-homogeneous sets all have size `< μ`. As a sanity
check, `localWitness_self_iff` proves that `LocalWitness κ κ ↔ ¬ CardinalCountableColorRamsey κ`,
using the definition copied in `Erdos1218/FCDefs.lean`.

## What is Lean-checked

All of the following is Lean-checked. There is no `sorry`, no `admit` and no new axiom. Every
declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.

`Erdos1218/TreeProduct.lean`: the combinatorial core, with no cardinal arithmetic beyond counting.
* `treeColoring c f`: the first-difference colouring of an injective family `f : I → ∀ k, X k`.
  A local colour `c` at level `k` is re-encoded as `0 ↦ 0` and `c ↦ Nat.pair k (c-1) + 1`.
  These are the disjoint injections `ι_k` of the paper.
* `treeColoring_noPosTriangle`: if no local colouring has a positive monochromatic triangle, the
  first-difference colouring has none either. The re-encoding remembers the level, so equal
  positive colours force equal first-difference levels. This shortens the paper's step 3.
* `nodeValues_isZeroHom`: for a `0`-homogeneous `A`, the values taken at level `k` by members of `A`
  through a fixed node form a `c k`-`0`-homogeneous set.
* `mk_le_of_isZeroHom`: if the local `0`-homogeneous sets have size `≤ λ`, then every
  `0`-homogeneous set has size `≤ (λ+1)^ℵ₀`. The proof is the tree-branch counting argument.

`Erdos1218/ClaimR.lean`: the cardinal arithmetic and the final statement.
* `aleph_add_one_power_aleph0_le`: Hausdorff's formula in the form
  `ℵ_(o+1)^ℵ₀ ≤ ℵ_(o+1) · ℵ_o^ℵ₀`. Countable sequences are bounded in `ω_(o+1)` by regularity.
* `aleph_nat_power_aleph0_lt`: if `2^ℵ₀ < ℵ_ω`, then `ℵ_n^ℵ₀ < ℵ_ω` for every finite `n`.
* `aleph_omega_add_one_le_prod`: König's inequality gives `ℵ_{ω+1} ≤ ∏_k ℵ_(n k)` when `k < n k`.
* `claimR`: the statement above.

The paper's proof uses `κ` branches with distinct `n_k`. The Lean proof chooses `n k ∈ N` with
`n k > k`. Distinctness is not needed, because the level is recorded in the colour.

## What remains paper-only

* **R-limit** (§4: the hypothesis forces `2^{ℵ_{m-1}} > ℵ_ω` by Erdős–Rado). It is not formalized here.
* Whether the hypothesis of Claim R holds in any model with `2^ℵ₀ < ℵ_ω`. This is **open**.
  In V[G] in particular, it is open whether `ℵ_n ↛ (ℵ_m,(3)_ω)²` holds for a fixed `m` and
  infinitely many `n`. Claim R makes no progress on that question.

## Reproduce

```
lake build Erdos1218.TreeProduct Erdos1218.ClaimR
lake env lean Erdos1218/ClaimR.lean   # prints the axiom report
```

CI: the main workflow (`ci.yml`) builds both modules as part of `lake build`, and the build log
prints their axiom reports. A dedicated audit workflow was prepared but is not included in
this branch. That workflow fails on `sorry` and checks the exact axiom set. The push token lacks the
GitHub `workflow` scope.
