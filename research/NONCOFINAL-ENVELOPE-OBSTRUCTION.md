# A nonmonotone activation obstruction via local envelope cofinality

Status: new Lean candidates, independent replay pending. The application
to generalized dominating numbers below uses the separate paper theorem
in RADO-CLUB-DOMINATION.md; that specialization is not a Lean target.

Put κ=ℵ_(ω+1), and consider arbitrary irreflexive local graphs on X_n,
with nonempty allowed sets P(β,n) for β<κ. Let J⊆ω satisfy

    |∏_{n∈J} X_n| < κ.

Suppose for each n outside J there is an independent D_n meeting every
P(β,n). Then robust arbitrary-row selection is impossible. Choose
r_β(n)∈P(β,n)∩D_n outside J, and any allowed value on J. The restrictions
r_β|J take fewer than κ possible values. Regularity gives κ many β
with the same restriction. Their rows have no edge at any coordinate:
outside J all values lie in the fixed independent D_n, and on J all
values agree. No monotonicity of P is needed.

For P(β,n)=X_n\U(β,n), where U are proper exclusion envelopes, the
independent hitting assumption holds at n precisely if the family
{U(β,n):β<κ} fails to contain some independent D_n in any member.
This gives an obstruction to all robust activation strategies with
noncofinal local envelopes outside a small exceptional product.
Both implications above are the exact Lean targets.

## Application to the Erdős–Rado route (paper)

Suppose X_n is the Erdős–Rado triple graph on a regular successor
θ_n=μ_n⁺<κ; every exclusion envelope U(β,n) induces a μ_n-colorable
graph (including unions of at most μ_n independent sets). The paper
theorem in RADO-CLUB-DOMINATION.md §3 establishes that a cofinal family
of chromatic envelopes for independent test sets must have size at
least d_(θ_n), the generalized dominating number at θ_n.

If d_(θ_n)>κ then the κ envelopes at coordinate n cannot be cofinal
for the independent tests. Choose D_n escaping containment in every
envelope. Thus if d_(θ_n)>κ for all but finitely many n, no robust
activation of these locally low-chromatic exclusion envelopes works.
For the finite exceptional set J, |∏_{n∈J} θ_n³|<κ by finite cardinal
multiplication. The same conclusion applies to any exceptional J with
product cardinal <κ.

In particular in the large Cohen test model of the club-domination
note (§5, conditional on the stated forcing preservation and name
support facts), d_(θ_n)=Θ>κ on all coordinates, so arbitrary
nonmonotone schedules of these exclusions fail robustly, even without
a single global label family or the earlier fixed slalom architecture.
This is stronger in scope than failure of the club-sequence sufficient
condition: it obstructs independently chosen low-chromatic exclusion
sets at every vertex. It does NOT rule out a particular coordinated
row choice, other local graphs, or an original negative-arrow witness.
It is not a forcing formalization.

## Next construction requirement

If the exceptional alphabets are all <κ, a robust Rado activation
must have infinitely many coordinates admitting local cofinal
chromatic envelope families of size ≤κ. In regimes with large
d_(θ_n), change the local graph or abandon robust arbitrary selection.
The remaining ZFC problem cannot be settled by nonmonotone scheduling
alone. No priority claim.

Sources: [Garti–Hayut–Shelah](https://arxiv.org/abs/2502.16625v2),
[Erdős–Rado 1960](https://www.renyi.hu/~p_erdos/1960-01.pdf), and the
repository's club-domination and activation-box notes. Two theorem
targets, two definition targets, independent Challenge and dedicated
three-kernel verification. No local tests, external submissions, or
new unconditional partition relation asserted.
