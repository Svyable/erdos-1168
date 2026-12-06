# Infinite capture versus one fixed infinite restriction

Status: paper-level reduction and Lean candidate. No claim of priority,
unconditional solution, or new registry entry.

## Motivation

PR #13 uses eventual capture of arbitrary cut sequences by narrow slaloms.
Inspect its direct collision proof: eventual capture is unnecessary. It is
enough that a slalom hits the given sequence of cuts infinitely often.
A slalom indexed before the selected row is active at all sufficiently
large coordinates; one hit beyond that threshold contradicts separation.

The question is whether this relaxation opens a genuinely new route.
For the large cut alphabets used here there is an exact reduction.

## Fixed-restriction theorem

Let B_n be nonempty alphabets, w_n arbitrary cardinal widths, and
κ infinite, κ≥2^aleph0. Assume |B_n|^(2^aleph0)=|B_n| eventually.

The following are equivalent:
(W) A family of at most κ width-w slaloms captures every f∈∏B_n
    at infinitely many coordinates.
(R) There is one infinite I⊆ω and a family of at most κ width-w
    slaloms such that every f is captured at EVERY n∈I by one member.

Both are also equivalent to eventual capture on one fixed infinite I
if κ bounds the number of finite changes needed on I (e.g. in our
application all |B_n|<λ<κ and λ is infinite).

Proof: discard the finite initial segment where the coding hypothesis
fails. Write C=[ω]^ω, so |C|=2^aleph0. Choose surjective decoders
d_n:B_n→B_n^C. Given a weak cover F=(S_a:a∈A), introduce the projected
family T_(a,J)(n)={d_n(x)(J): x∈S_a(n)} for J∈C.
Every projection still has width ≤w_n; there are at most κ members.

Suppose no I∈C works for this projected family. For each I choose a
row f_I such that no T_(a,J) captures f_I on all of I. Encode the
simultaneous tuple (f_I(n):I∈C) by a single g(n) at each n. Some S_a
captures g infinitely often; let I be that infinite hit set. For every
n∈I, f_I(n)=d_n(g(n))(I)∈T_(a,I)(n), contradicting its choice.
The converse is immediate. To turn eventual into everywhere capture
on I, close under modifying finitely many coordinates to contain a
specified value (assuming widths positive). The number of modifications
is at most max(aleph0,sup_n |B_n|), which is ≤κ in the application.

Thus the weak covering number at infinite cardinal bounds ≥continuum
is exactly the minimum restricted strong covering number, when finite
changes are cheap. This is a statement about the large alphabet regime,
not a claim about the usual finite-alphabet real invariants.

## Application to Erdős 1168

For strong-limit λ=aleph_omega, κ=λ^+, X_n of cardinal θ_n increasing
cofinally in λ, B_n=P(X_n), w_n=μ_n with θ_n>2^μ_n and μ_n increasing
cofinally in λ. Eventually θ_n≥2^aleph0, so
  |B_n|^(2^aleph0) = (2^θ_n)^(2^aleph0) = 2^θ_n = |B_n|.
Both widths and alphabets remain cofinal along any infinite subsequence.
Therefore a weak cover is sufficient by the direct cut-slalom proof
and is equivalent (at bound κ) to an ordinary cover after thinning.
In particular, one need not solve the full gapless localization
problem; one may choose a fixed sparse subsequence. Conversely,
weak capture alone does not remove the need for a small localization
cover on SOME subsequence.

When b_n=μ_n^{+d} for a fixed positive finite d, combine with PR #9's
finite-successor criterion. The exact remaining PCF-style question
for this specific approach is:
  Does some infinite I⊆ω have small eventual dominating families
  in every one of the d intermediate products simultaneously?
A single ordinary scale on an unrelated sequence does not suffice.
The gapless PCF obstruction applies only if the retained intervals
still cover a tail of the regular alephs. No contradiction with
the gapped forcing model.

## Prior art and review boundaries

* Takashi Yamazoe, [Notes on slalom prediction](https://arxiv.org/abs/2503.03240),
  distinguishes infinite, local, and global localization; consult
  definitions and Tukey reductions in §§2–4. The coding above uses
  very large alphabets, not the finite/natural alphabets of those
  classical systems. Do not claim to invent infinite localization.
* Klausner–Mejía, [Cichoń's diagram and localisation cardinals](https://doi.org/10.1007/s00153-020-00746-3),
  and Cardona–Mejía, [Localization and anti-localization cardinals](https://arxiv.org/abs/2305.03248),
  provide the relevant ordinary relational systems.
* Garti–Hayut–Shelah, [arXiv:2502.16625v2](https://arxiv.org/html/2502.16625v2),
  §2 and Appendix Lemma 4.10. The gapped finite-successor strategy
  uses their existing forcing results; the present argument does
  not prove the required simultaneous small products in ZFC.

The exact large-alphabet fixed-restriction reduction was not identified
in this limited search. It is an elementary coding argument and may
have prior formulations. No novelty claim. WeakLocalization.lean
checks the abstract surjective-code version and cardinal bound at
universe zero. Cardinal specialization, combination with PR #9/#13,
and independent Comparator verification remain separate gates.
