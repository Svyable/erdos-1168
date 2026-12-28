# Deleting vertices separately in every colour

Let μ be infinite, κ = μ⁺, and let a witness be a countable pair
colouring on κ with no full zero set and no positive monochromatic
triangle. Full means size κ. Write 𝔠 for the continuum.

For each positive colour n+1 choose a set Dₙ of vertices. Require that
Dₙ can be labelled by reals so that each vertex has at most μ neighbours
of its own label inside Dₙ in that colour. Call such a set disposable
for n+1. Delete all edges of colour n+1 incident to Dₙ by setting them
to zero. A vertex discarded for one colour can still be used in others.

## Exact threshold

Every such operation preserves every witness on κ if and only if 𝔠 ≤ μ.
This includes equality. The Lean theorem is `preserves_iff`.

For the forward construction when 𝔠 ≤ μ, record one label per colour
at each vertex, with a separate symbol for being outside Dₙ. There
are at most 𝔠 countable records, so any full set contains a full
constant-record subset. On that subset, each vertex has at most μ
deleted neighbours per colour. A maximal independent set for the
deleted edges must be full, since otherwise at most μ vertices and
their at most μ neighbours each would cover κ. On this full subset
the original colouring is unchanged on every distinct pair. This is
`full_agreement`, which works without any triangle hypothesis.

If 𝔠 > μ, the distinct-branch binary construction gives a witness
on κ. Label the vertices injectively by reals. Every vertex set is
then disposable in every colour, so the entire witness can be erased.

## Consequence for Erdős 1168

Take μ = ℵ_ω and assume 𝔠 ≤ μ. Fix any witness, any full set A, and
any permitted deletion sets inside A. For each colour remove also all
vertices of degree at most μ in the surviving graph on A. Call the
remaining centres Sₙ. If Sₙ is itself disposable, discard the colour
on A entirely. These combined deletions are permitted because a union
of at most 𝔠 disposable sets is disposable. Encode a piece index and
a label in that piece by one real. This covers up to 𝔠 rounds of
low-degree deletion, including overlapping pieces, by `disposable_rounds`.

Apply the hereditary forward-core theorem to the resulting witness.
By `robust_centres_1168`, outside one exceptional set of size at most μ
in A, every x has infinitely many distinct positive colours n+1 with
all of the following properties.

* x belongs to Sₙ.
* x has κ later neighbours of that colour in Sₙ.
* Every real labelling of Sₙ leaves some centre y with κ neighbours
  of that colour in Sₙ sharing the label of y.

The centre y can depend on the labelling and need not be x. The
exceptional set can depend on A and the chosen deletions. No
intersection over all choices is claimed. This constrains witnesses
and does not establish their existence in ZFC. No priority claim.
