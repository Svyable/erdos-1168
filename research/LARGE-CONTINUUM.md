# Erdős 1168: the large-continuum case

Statement (Solution.lean, also stated independently in Challenge.lean):

```lean
theorem Erdos1168.erdos_1168.variants.under_large_continuum
    (hc : ℵ_ (ω + 1) ≤ (2 : Cardinal.{0}) ^ ℵ₀) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{v})

theorem Erdos1168.erdos_1168.variants.under_stick_or_large_continuum
    (h : StickAtAlephOmega ∨ ℵ_ (ω + 1) ≤ (2 : Cardinal.{0}) ^ ℵ₀) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{v})
```

Proof (Erdos1218/LargeContinuum.lean): code the vertices injectively by binary
sequences and colour a pair by one plus the first index where the codes differ.
No pair gets colour 0, so no zero-homogeneous set has two points. Three distinct
sequences with the same first-difference index would give three pairwise distinct
bits at that index, which is impossible.

Scope: this is the classical case 2^{cf λ} ≥ λ⁺ recorded in the introduction of
Garti–Hayut–Shelah, *On a problem of Erdős and Hajnal*, arXiv:2502.16625v2
(25 June 2026), going back to Erdős–Hajnal–Máté–Rado. No novelty is claimed. It
does not resolve the ZFC question, which that paper reports as open. Together with the local
power case, the cases still open in ZFC are those with 2^ℵ₀ < ℵ_ω and
2^ℵ_ω > ℵ_(ω+1): either ℵ_ω is not a strong limit, or it is a strong limit where
SCH fails (unless stick at ℵ_ω happens to hold).

Axioms: `#print axioms` gives only propext, Classical.choice, Quot.sound.
AI-assisted formalization.
