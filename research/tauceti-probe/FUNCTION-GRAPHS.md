# Single-name Boolean graph bridge

AI-assisted, 2026-12-07. This is an explicit Boolean-value result with
Lean candidates, not a forcing extension or a proof of ZFC soundness.

For a single Boolean name F, and ground domain and codomain codes
a:I→PSet and c:X→PSet, define
M(i,x) = || check({{a(i)},{a(i),c(x)}}) ∈ F ||.
At a Boolean condition b require:
1. b ≤ sup_x M(i,x) for each i (local totality);
2. b ∧ M(i,x) ∧ M(i,y)=0 for x≠y (local functionality).
These are stated explicitly, rather than assuming a function-evaluation
operation or a theorem about satisfaction of an arbitrary ZFC formula.

Mix the canonical names check(c(x)) along the coefficients b∧M(i,x).
The coefficients have join b and are pairwise disjoint by functionality.
Tau Ceti's le_eqVal_mix gives b∧M(i,x)≤||t_i=check(c(x))||.
If c is extensional-injective, Boolean equality transitivity and
the zero equality of inequivalent canonical names show the reverse
localized equality: b∧||t_i=check(c(x))|| = b∧M(i,x).
Thus these are actual coordinate names for the bounded matrix.

Under the Easton prefix/tail hypotheses, |I|≤μ and cf(X)>μ,
apply the earlier decision-range theorem to t_i. It gives a tail
strengthening q' and a threshold z such that no value x≥z can be
decided under (p,q'). The exact possible-value/Boolean meet equivalence
then implies e(p,q')∧M(i,x)=0 for every i and every x≥z.
By distributivity over arbitrary joins, the graph cannot have
Boolean cofinality value at least e(p,q), since e(p,q') is nonzero.

This proves no cofinal canonical graph at the Boolean matrix interface.
No assumption of existence of a generic filter is needed for it.

Remaining semantic obligations:
- connect these explicit local totality/functionality/cofinality
  inequalities to bounded first-order function and ordinal formulas
  on a sufficiently rich domain of names;
- verify Kuratowski pair injectivity and canonical ordinal coding
  for the intended ground sets;
- establish the relevant generic quotient/truth or Boolean-model
  semantics and preservation transfer.
The tagged snapshot has Mixing and Truth, but Generic, GroundValue
and BName/Distributive paths were not retrievable at that pin.
Do not silently import untagged main to fill the gap.

Five named theorem audits are added. CI must pass before reporting
machine verification. Root toolchain and Comparator remain unchanged.

Source: https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-06/TauCeti/SetTheory/Forcing/BName/Mixing.lean
