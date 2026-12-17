# Lamport-style audit of PR #19 (triangle amalgamation, local links, localization barrier)

Audited revision: `bb4eb7ee41dbfb4b77f7680429073e9725686981` (branch
`research/triangle-amalgamation-and-link-reduction`), files
`research/TRIANGLE-AMALGAMATION.md` and `Erdos1218/TriangleAmalgamation.lean`.
CI run 47710670207 passed at this revision. Its build log prints
`negative_of_consistent_catalogue` with axioms `[propext, Classical.choice, Quot.sound]`.

This is a model-assisted review artifact, not a machine-checked proof of the paper parts
and not a referee report. Notation: λ = ℵ_ω, κ = λ⁺, N(κ) means κ ↛ (κ,(3)_ω)².

## 0. Frozen claims

| id | location | claim (paraphrased exactly) | form |
|----|----------|-----------------------------|------|
| P1 | §1 | Sh:620 Def. 6.12 defines Pr_{θ,σ}(η,μ); ¬Pr_{2,ℵ₁}(κ,λ) is the signed-family target of SIGNED-SEPARATION.md | prior art |
| P2 | §1 | Sh:620 Claim 6.14 relates finite-coordinate signed families to free caliber of products; §6.11 reports consistency of positive caliber at a strong-limit singular successor, citing Gitik–Shelah | prior art |
| T1 | §2 | countable catalogue, all triples of an entry jointly extendible, no object certifies a monochromatic triangle, union meets every κ-set ⇒ N(κ) | Lean + paper |
| T1′ | §2 | same with joint extendibility only for the three decisions of a triangle | paper |
| T2a | §2 | if a σ-3-linked P forces a witness and preserves κ, the ground model has a witness | paper |
| T2b | §2 | σ-3-linked ⇒ κ-Knaster for uncountable regular κ | paper |
| T2c | §2 | κ-Knaster forcing preserves a ground witness | paper |
| T2d | §2 | separable random forcing is σ-3-linked | paper |
| T3 | §3 | coarse E_n, backward links properly ℕ-colourable, union meets every κ-set ⇒ N(κ); converse holds | paper |
| T3′ | §3 | finitely many earlier completions of each edge per coarse class ⇒ N(κ) | paper |
| T4 | §3 | a single graph on κ meeting every κ-set contains arbitrarily large finite cliques | paper |
| T5a | §4 | triangle-free G with infinite χ(G)=θ has an induced matching of size θ, hence ≥ 2^θ maximal independent sets | paper |
| T5b | §4 | μ<θ infinite: no family of ≤θ μ-colourable sets is cofinal for independent sets | paper |

## 1. Conversion (hierarchy, no invented lemmas)

Each claim decomposes into the steps already written in the PR; no step needed a
lemma the PR does not state. The Lean statement of T1 is the all-triples variant
(`hjoint` quantifies over any three members of an entry), which is the stronger
hypothesis the paper names explicitly; T1′ is not formalized. The Lean conclusion
`¬ CardinalCountableColorRamsey κ` is the repository's frozen target definition
(FCDefs.lean). No witnesses, citations or repairs were added during conversion.

**Conversion verdict: PASS.**

## 2. Forward audit (assumptions → conclusion)

* P1. Checked against arXiv math/9804156 (printed p. 53–54): "Pr_{θ,σ}(λ,µ) means: if f_α is a
  partial function from µ to θ such that |Dom(f_α)| < σ for α < λ, then some f ∈ ^µθ extends λ of
  the functions f_α." With θ=2, σ=ℵ₁, λ:=κ, µ:=λ this is exactly the negation of the signed target
  (pairwise compatibility of binary partial functions = joint extendibility). **Verified.**
* P2. Claim 6.14(b) uses finite functions f_i^α from χ_i to {0,1}: **verified**. Conclusion 6.11 is
  stated for ℶ_ω^{+ℓ}, "assuming the consistency of large cardinals", and the dual property its proof
  uses ("for every µ⁺ open sets there is a point belonging to µ⁺ of them", phrased via 6.12) has
  parameters θ=µ on a countable index set, not θ=2 on λ. The PR already says not to infer the ℵ_ω
  version. **Verified with a precision gap (G1).**
* T1. Each catalogue graph G_n is triangle-free by `hjoint` + `hvalid`; least-index colouring via
  `CoordinateCollision.negative_of_cover`. **Lean-checked in CI** (run above).
* T1′. Only the three triangle decisions need a common extension; the proof uses nothing else. **Sound.**
* T2a. Catalogue entries (k,m): k indexes 3-linked pieces, m a positive colour. An edge enters G_{k,m}
  when some p in piece k forces colour m. Three such conditions in one piece have a common extension
  forcing a monochromatic triangle, contradiction. Coverage: 1 ⊩ "Ǎ is not 0-homogeneous", so some p
  and e⊂A decide a positive colour. The restriction below a condition is handled. **Sound.**
* T2b. Pigeonhole of κ conditions into countably many pieces, κ regular uncountable. **Sound.**
* T2c. Choose κ distinct forced members with conditions, thin to a pairwise compatible κ-family; any
  two members are then forced to have colour 0, which is a ground fact. **Sound.**
* T2d. Lebesgue density gives a basic clopen b with μ(a∩b) > 2μ(b)/3; three such a's meet inside b by
  the union bound. **Sound** (separable measure algebra only, as stated).
* T3. Refined colour of βγ (β<γ) is (n, f_{n,γ}(β)). In a monochromatic triangle α<β<γ, αγ and βγ give
  equal link colours at γ while αβ ∈ E_n makes α,β adjacent in that link. Converse: positive colour
  classes have edgeless links. **Sound, and now Lean-checked** (see `Erdos1218/LinkRefinement.lean`,
  this branch: `negative_of_link_colouring`, `negative_iff_link_colouring`).
* T3′. Lexicographic edge order (top endpoint, then lower). Both other edges of a triangle αβγ
  precede βγ, so a finite forbidden set suffices. A per-class colouring is combined by least class.
  **Sound.**
* T4. If every vertex of a κ-set A had ≤ λ neighbours in A, greedy recursion of length κ gives an
  independent κ-set (κ = λ⁺ regular). Recurse inside a κ-neighbourhood. **Sound.**
* T5a/T5b. Removed sets are unions of < θ independent neighbourhoods (plus one independent set of
  chosen vertices in T5b), so their chromatic number is < θ even for singular θ. **Sound.**

Gap register (none blocks a stated claim):

| gap | severity | description | status |
|-----|----------|-------------|--------|
| G1 | minor (precision) | P2's summary of Sh:620 6.11 should say it is at ℶ_ω^{+ℓ}, assumes large cardinals, and the dual Pr-instance has different parameters from Pr_{2,ℵ₁}(κ,λ) | open (text edit) |
| G2 | formal coverage | T1′, T2*, T3′, T4, T5 are paper-only | T3 closed on this branch; others open |
| G3 | process | PR #19 conflicts with main in `Erdos1218.lean` (import list only) | trivial rebase |
| G4 | wording | PR body says "two local triangle-refinement criteria"; both are present, one (T3) now formalized | none |

**Forward verdict: PASS (no mathematical error found; one precision gap).**

## 3. Reverse audit (conclusion → supporting obligations)

Question: does PR #19 *narrow* the unconditional problem, as its title and the portfolio note suggest?

* T1 and T3 are **equivalent reformulations** of N(κ): T3's converse is in the PR and now in Lean
  (`negative_iff_link_colouring`). T1 is likewise necessary: take the trivial catalogue of a witness.
  They narrow nothing logically; their value is as *search interfaces* (what data to construct).
* T2a–T2c are genuine **method restrictions**: the truth value of N(κ) cannot change under
  σ-3-linked forcing, and N(κ) is preserved upward by κ-Knaster forcing. These constrain any future
  independence proof (positive-relation consistency), not ZFC proofs.
* T5 is a **barrier** for one proof strategy (chromatic localization), consistent with the existing
  PCF obstruction notes.
* T4 is a necessary-condition lemma (EDM-style).

Every conclusion stated in the PR body ("conditional reductions, not an unconditional solution; no
priority claim") is supported by the forward audit. The stronger informal reading "narrows the
unconditional problem" is supported only in the methodological sense above.

**Reverse verdict: PASS for the PR's own claims; QUALIFIED for "narrowing" (equivalences + method
barriers, not a reduction to a strictly weaker hypothesis).**
