# A fixed endpoint with arbitrarily many successive choices

Write μ = ℵ_ω and κ = μ⁺. Assume the continuum is at most μ. Work
inside A ⊆ κ with no κ-sized zero set. Positive colours have no
monochromatic triangles. The statements below use the original order
and colouring. A full set has size κ.

## What is forced

There is one pool D ⊆ A and one family F of subsets of A, each of
size at most μ in the sense that |D|, |F| ≤ μ. Members of F can be full.
The starting region A belongs to F. Pick **any** endpoint y in A outside
D. In every region R in F containing y, even after the history is
known, prescribe a colour cutoff m and a multiplicity θ < μ.

There is an n ≥ m such that the following hold in colour n+1.

* No real labelling of R reduces every same-label degree to at most μ.
* The set of later neighbours of y in R is full.
* More than θ earlier centres x in D ∩ R are adjacent to y. For each
  offered x, its later neighbours in R form a full region in F containing y.

Choose any offered x and continue inside its region. Each such step
strictly increases the chosen centres. The two full sets of later
neighbours of x and y are disjoint by triangle-freeness. Thus one can
keep y through every finite step, even though taking the other side
would lose y. This gives no full-sized intersection at a limit stage.

## Why the same colour works

Within R discard for each colour all vertices whose forward degree
is at most μ. Each such vertex has at most μ predecessors, so the
discarded set has degree at most μ in that colour. Also discard any
entire colour that admits a real labelling of defect at most μ.
The full-agreement theorem preserves the absence of a full zero set.
Apply the large-fibre fan theorem to this trimmed colouring. Close its
small pool downwards inside R. Every surviving edge from the original
pool to an outside endpoint now has both required forward degrees
in the original colouring. The fan has infinitely many distinct
colours, which handles any cutoff.

Index all possible continuations by finite lists of pool slots and
colour indices. There are at most μ lists and each contributes at most
μ centres. Their union is the promised D. This argument does not count
infinite histories and needs no hypothesis on μ to the power ℵ₀.

## A contradiction test

For the chosen endpoint, rank the regions in any well-order. Pick a
minimum-rank region containing the endpoint. Every offered continuation
has rank at least that minimum. This defeats even a rule that allows
up to θ nondecreasing choices in each eligible late colour, where θ
and the cutoff may depend on the region. The theorem
`zero_of_descent` turns such a rule, for one adverse endpoint after
each proposed pool, into a full zero set **inside A**.

The theorem `negative_iff_persistent` is an equivalence in the
small-continuum case. It does not construct a colouring. A universal
descent argument using only these arithmetic assumptions would
conflict with the known local-power construction. The unresolved
case needs an ingredient specific to the gap in that construction.
No priority claim is made.
