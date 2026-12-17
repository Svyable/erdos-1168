# Witnesses inside the extension: the case Θ_n = ℵ_{ω+2}

2026-12-06. AI-assisted research note (ProofBot). No solution of Erdős 1168, no priority claim.
Notation follows `EASTON-FULL-PRODUCT.md`: λ = ℵ_ω, κ = λ⁺, N(κ) is κ ↛ (κ,(3)_ω)². V ⊨ GCH,
P = ∏_{1≤n<ω} Add(ℵ_n, ℵ_{ω+2}) with full support, and G is P-generic over V.
Status tags: **[proved]** means the argument is written out in full here, but has been checked
only by its author. **[written, unreviewed]**. **[open]**.

**Outcome.** N(κ) in V[G] is **still undecided**. No witness was found. Instead, three natural
classes of in-extension witnesses are ruled out (O1–O3). They are the slalom criterion of PR #17,
stick-type families, and first-difference colourings of generic subsets of ω₁. Each of these
obstructions also holds in models where N(κ) is *true* (Theorem E1 with Θ_1 > κ). So none of
them is evidence for the positive relation. What remains is reduced to a tree problem at
heights ω₂, …, ω_n (§5).

## 0. The model

**M0 [proved].** V[G] preserves all cardinals and cofinalities. It satisfies 2^ℵ₀ = ℵ₁,
2^{ℵ_n} = ℵ_{ω+2} for 1 ≤ n < ω, and 2^λ = ℵ_{ω+2}. So V[G] lies in R_nsl.

*Proof.*
* *No new reals.* Every factor is countably closed, so the full-support product is countably
  closed and adds no reals.
* *ℵ_n is preserved.* Write P = P_{≤n} × P_{>n}. P_{>n} is ℵ_{n+1}-closed. P_{≤n} is a finite
  product of Add(ℵ_j, ℵ_{ω+2}) with j ≤ n. Under GCH it is ℵ_{n+1}-cc (Δ-system lemma,
  ℵ_n^{<ℵ_n} = ℵ_n). By Easton's lemma it stays ℵ_{n+1}-cc over V^{P_{>n}}.
* *κ stays regular.* For each n, V^{P_{>n}} has no new ℵ_n-sequences, so cf κ > ℵ_n there.
  The ℵ_{n+1}-cc forcing P_{≤n} adds no cofinal map ℵ_n → κ. So cf^{V[G]}(κ) ≥ ℵ_ω. Since
  cf κ is regular and ℵ_ω is singular, cf^{V[G]}(κ) > ℵ_ω, so κ is still a regular cardinal.
* *P is ℵ_{ω+2}-Knaster.* A condition has support of size ≤ ℵ_ω. The Δ-system lemma applies
  to ℵ_{ω+2} such supports because ℵ_{ω+1}^{ℵ_ω} = ℵ_{ω+1} under GCH. There are at most
  2^{ℵ_ω} = ℵ_{ω+1} possible restrictions to a root of size ≤ ℵ_ω.
* *Cardinal arithmetic.* |P| = ℵ_{ω+2}^{ℵ₀} = ℵ_{ω+2}. Counting nice names gives
  2^λ ≤ (ℵ_{ω+2}^{ℵ_{ω+1}})^{ℵ_ω} = ℵ_{ω+2}. Block 1 gives 2^{ℵ_1} ≥ ℵ_{ω+2}. ∎

**E2′ [proved]** (strengthens E2 in `EASTON-FULL-PRODUCT.md`). Let P ≅ P_A × P_B be any
coordinate factorization with V^{P_A} ⊨ 2^λ = κ. Then P_B is **not κ-cc**, in V or in V^{P_A}.
So no chain-condition argument of any kind, not only Lemma K, can carry an EHR witness from
V^{P_A} to V[G].

*Proof.* By E2, P_B has a nonempty block at infinitely many n. The E0 construction on those
blocks gives ℵ_ω^{ℵ₀} = κ pairwise incompatible conditions. Incompatibility is absolute, and
P_B is the same poset in V^{P_A}. ∎

## 1. The slalom criterion of PR #17 fails

PR #17 §2 (`RADO-TWO-PRODUCTS.md`) derives N(κ) from the following data:
* triangle-free graphs G_n on θ_n = μ_n⁺ with ℵ_n ≤ μ_n < λ;
* a κ-sized family of slaloms of width μ_n that captures every sequence of independent sets
  infinitely often.

**O1 [proved, ZFC].** If 2^{ℵ_1} > κ, then no such family exists, for any choice of the G_n and
μ_n. In particular none exists in V[G].

*Proof.*
1. |G_n| ≥ ℵ_2 and G_n has no K_3. By Dushnik–Miller (θ → (θ, ω)² for infinite θ), G_n has an
   independent set of size θ_n ≥ ℵ_1. So G_n has at least 2^{ℵ_1} > κ independent sets.
2. Given κ slaloms, at most κ · μ_n = κ sets appear as entries at coordinate n. Choose an
   independent D_n outside them.
3. Then ⟨D_n⟩ is captured by no slalom at any n. ∎

So the two-product theorem of PR #17 is unavailable in V[G] for two reasons: its arithmetic
hypothesis 2^{μ_n⁺} = μ_n^{++} fails, and so does its conclusion-side criterion. O1 also shows
the criterion is **not necessary** for N(κ). The E1 models with Θ_1 > κ satisfy 2^{ℵ_1} > κ and
N(κ).

## 2. Stick-type families fail

**O2 [proved].** In V[G], for every family F of at most κ uncountable subsets of κ there is
X ⊆ κ with |X| = κ that contains no member of F. In particular `Stick1168` (repository Lean,
`Erdos1218/Stick.lean`) fails in V[G]. This extends E0′, which covered only ground families,
to all families in the extension.

*Proof.*
1. *F lives on few coordinates.* By M0, P is ℵ_{ω+2}-cc. A nice name for F, coded as a subset
   of κ × κ, uses κ antichains of size ≤ κ. Each condition has support ≤ ℵ_ω. So there are sets
   A_n ⊆ ℵ_{ω+2} with |A_n| ≤ κ such that F ∈ V[G_A], where P ≅ P_A × P_B along these
   coordinates.
2. *A fresh generic set.* Choose distinct ζ_α ∈ ℵ_{ω+2} ∖ A_1 for α < κ. Let g be the block-1
   generic and X = {α < κ : g(ζ_α, 0) = 1}. G_B is P_B-generic over V[G_A] by the product lemma.
3. *X is large.* Block-1 conditions are countable, so density gives X ⊄ β for every β < κ.
   Hence |X| = κ.
4. *X avoids F.* For uncountable S ∈ V[G_A], the set of q ∈ P_B with q(ζ_α, 0) = 0 for some
   α ∈ S is dense and lies in V[G_A]. So S ⊄ X. ∎

Again, this is not an obstruction to N(κ) itself: the E1 models with Θ_1 > κ satisfy the
hypothesis of the same argument together with N(κ). It does show that every EHR-style witness
in V[G] must come from something other than a stick family.

## 3. First-difference colourings of generic subsets of ω₁ fail

A natural attempt (task idea (2)) takes distinct x_α ∈ 2^μ (α < κ), for example generic
subsets of ω₁ from block 1. It colours {α, β} by h(x_α ∧ x_β), where x ∧ y ∈ 2^{<μ} is the
longest common initial segment and h : 2^{<μ} → ω + 1 is arbitrary (0 is the "free" colour).
For μ = ω and h(s) = |s|, this is the Z1 witness when 2^ℵ₀ ≥ κ.

**O3 [proved, ZFC].** Suppose cf μ > ω and 2^{<μ} < κ. Then no colouring of this form
witnesses N(κ): either some positive colour has a triangle, or there is a 0-homogeneous set of
size κ. In V[G] this applies to μ = ω₁, where 2^{<ω₁} = 2^ℵ₀ = ℵ₁. So first-difference
colourings of any κ subsets of ω₁ fail, whether or not they are generic.

*Proof.*
1. *Big nodes.* Call s ∈ 2^{<μ} big if |{α : s ⊆ x_α}| = κ. There are < κ nodes, each non-big
   node has < κ extensions, and κ is regular. So fewer than κ indices α have a non-big initial
   segment. Call the remaining indices good. Let B be the set of big nodes, and call s ∈ B
   splitting if s⌢0, s⌢1 ∈ B.
2. *Triangles.* Suppose s ⊊ t are splitting with s⌢e ⊆ t and h(s) = h(t) = i ≥ 1. Pick
   members x ⊇ s⌢(1−e), y ⊇ t⌢0 and z ⊇ t⌢1. Then x ∧ y = x ∧ z = s and y ∧ z = t, which is a
   triangle of colour i.
3. *No triangles forces a bound.* If there are no triangles, then for each good α the
   splitting nodes on x_α with positive colour have pairwise distinct colours. So there are
   countably many of them, and since cf μ > ω they lie below some δ_α < μ.
4. *Pigeonhole.* There are < κ pairs (δ_α, x_α↾δ_α) and κ good α. So κ good α share one pair
   (δ, s).
5. *Homogeneity.* For two such α ≠ β, the node u = x_α ∧ x_β has |u| ≥ δ. It lies in B together
   with u⌢0 and u⌢1, because the branches are good. So u is a splitting node on x_α above δ_α,
   which forces h(u) = 0. These κ indices form a 0-homogeneous set. ∎

The colouring may depend on the whole meet node, not just its length, so O3 covers every
"first difference plus relabelling" scheme at ω₁. It does not cover colourings that look at
more than the meet, for example the pair (x_α ∧ x_β, values of other coordinates).

## 4. What the obstructions do and do not say

* None of O1–O3 uses anything specific to Θ_n = ℵ_{ω+2} for n ≥ 2. Each holds in some E1 model
  where N(κ) is true. So they are **method obstructions**, not evidence for
  κ → (κ,(3)_ω)².
* Remaining witness sources in V[G]:
  * first-difference colourings at heights μ ∈ {ω₂, …, ω_n, …}, where 2^{<μ} = ℵ_{ω+2} > κ and
    O3 does not apply;
  * colourings using more than the meet;
  * non-coordinate quotients (not covered by E2/E2′).

## 5. The remaining tree problem [open]

Fix 2 ≤ n < ω and μ = ω_n. In V[G], consider distinct x_α ∈ 2^μ (α < κ) with their
generated tree T, and h : T → ω + 1. Steps 2–3 of O3 do not use cardinal arithmetic.

**O4 [proved].** h ∘ ∧ witnesses N(κ) if and only if both of the following hold:
* (i) no two comparable splitting nodes of T in the configuration of step 2 share a positive
  colour;
* (ii) every κ-subfamily contains α ≠ β with h(x_α ∧ x_β) > 0.

Under (i), every branch has only countably many positively coloured splitting nodes, all
below some δ_α < μ. Then for every node s, the set Y_s = {α : s ⊆ x_α, δ_α ≤ |s|} is
0-homogeneous. So a witness needs |Y_s| < κ for all s. This is possible only because T can
have κ nodes, and the pigeonhole of O3 step 4 then fails. Whether some T in V[G], generic or
not, satisfies (i) and (ii) is **open**. A positive answer would give N(κ) in V[G]. A negative
answer for all n would extend O3 to every first-difference scheme in V[G].

*Proof of O4.* (⇒) holds by step 2 and the definition of witness. (⇐) Every triangle in a
first-difference colouring has meets (s, s, t) with s ⊊ t splitting as in step 2, so (i)
excludes monochromatic positive triangles, and (ii) is exactly the absence of a κ-sized
0-homogeneous set. ∎ (Here "splitting" refers to T itself. When the family realizes both
sides of a node, the triangle is realized.)

## 6. Lean

`Erdos1218/KnasterPreservation.lean` formalizes the combinatorial core of "κ-Knaster forcing
preserves a witness" (PR #19 §2; E1 step 7), with an abstract forcing relation:

* `no_large_forced_family`: suppose the ground colouring has no 0-homogeneous set of size κ,
  the conditions are κ-Knaster, and `forces` is sound for a 0-homogeneous name. Then no
  injective κ-family of decided elements exists.
* `isKnaster_partial_maps`: Lemma K packaged as `IsKnaster` for partial binary maps with
  domains of size ≤ ν on an index set of size ≤ 2^(ν⁺).
* `no_large_forced_family_partial_maps`: the two results combined.

All three depend only on `[propext, Classical.choice, Quot.sound]`.

Not formalized:
* forcing itself, namely the step from a name for a κ-sized homogeneous set to the injective
  family of decided elements, which uses regularity and preservation of κ;
* O1–O4.

## 7. Next steps

1. Decide the tree problem of §5 at μ = ω₂ in V[G]. A first test case is T generated by κ
   block-2 generic subsets of ω₂ together with h ∈ V[G]. Genericity gives strong
   non-homogeneity of T, which might be used to show (i) ⇒ ¬(ii).
2. Get an independent review of M0 and O2, which carry the Easton-lemma and nice-name
   bookkeeping, and of E1 steps 3–4.
3. Formalize O3 in Lean. It is pure tree combinatorics plus regularity of κ.

**Update (follow-up).** §5 at μ = ω₂ is taken up in `GENERIC-TREE-OMEGA2.md`:
* the natural generic tree fails for every h (G1);
* every first-difference witness has a cofinality-ω core (O5);
* Claim R gives a local sufficient condition.

O3 is now Lean-checked in the stronger node-count form O3′ (`Erdos1218/FirstDifference.lean`).
The review list is in `REVIEW-REQUEST.md`.
