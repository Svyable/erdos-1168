# Tau Ceti: isolated dependency and theorem probe

2026-12-07. AI-assisted. This nested package does not modify the root
toolchain, Mathlib lock, Challenge, Solution, or Comparator configurations.
No existing result depends on it. No proof execution or migration is
claimed until the probe has built.

## Verified source pins

The published release v4.37.0-rc1 (2026-11-20) has Lean
v4.37.0-rc1 and Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8.
The set-theory files below were not retrievable at those paths in that
release. The later audited nightly main-2026-12-06 contains them.
Use that tag, whose resolved commit is
79495949403d3364e5683261eab326029b24eeea and whose manifest pins Mathlib
9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52, still on Lean v4.37.0-rc1.

Sources (exact tag):
- https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-06/lean-toolchain
- https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-06/lake-manifest.json
- https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-06/SECURITY.md
- https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-06/docs/toolchain-tags.md

The security policy advises using tagged audited snapshots, not arbitrary
main commits. Its source audit is limited and is not a guarantee of safety.
Run first in a disposable environment with no credentials.

## Run in the nested package

From the repository root:

    cd research/tauceti-probe
    lake update
    python3 - <<'PY'
    import json
    packages = {p["name"]: p["rev"] for p in json.load(open("lake-manifest.json"))["packages"]}
    assert packages["TauCeti"] == "79495949403d3364e5683261eab326029b24eeea"
    assert packages["mathlib"] == "9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52"
    print("Both direct dependency commits match the audited snapshot.")
    PY
    lake build

Retain the generated lockfile and exact toolchain output on a successful
run; inspect both named axiom reports for only the standard allowed axioms.
The current root CI does not compile this nested project.

## Exact leverage found in source

At the tagged snapshot, inspected the actual declarations, not merely
the proposed roadmap:
- SetTheory/Forcing/Distributive.lean:
  TauCeti.Forcing.IsLtClosed.isLtDistributive and
  IsCountablyClosed.isCountablyDistributive. Probe attempts to derive
  full-support product countable distributivity from coordinate closure.
- SetTheory/Forcing/ChainCondition.lean:
  TauCeti.Forcing.IsKnaster, IsSigmaLinked.isKnaster, IsKnaster.isCCC.
  IMPORTANT: IsKnaster here is the uncountable-subset/countable-chain
  condition, not the arbitrary-cardinal kappa-Knaster needed by our
  preservation proof. A cardinal-parametric bridge is still needed.
- SetTheory/Forcing/PName.lean: names and valuation, including
  TauCeti.Forcing.PName.val. Generic extension/cardinal preservation
  must be established separately; closure alone is not a proof of it.
- SetTheory/Cardinal/Partition/ErdosRado.lean: Cardinal.erdos_rado,
  the classical finite-exponent positive partition theorem, useful
  for local obstructions. It is NOT the negative EHR65 theorem.
- SetTheory/Cardinal/Partition/Pigeonhole.lean:
  TauCeti.infinite_pigeonhole_set_lift, useful for universe-polymorphic
  thinning.

No applicable formal PCF theorem, Easton full-support cardinal
preservation or generalized Cohen forcing theorem was established by
this source audit. The roadmap is not a proof; verify each needed
declaration's exact hypotheses and axiom dependencies before use.

## Acceptance gate

First build the probe independently. If it succeeds, use the new library
for a separate forcing formalization lane and compare its results against
independent statements. Keep the existing Lean 4.35.0-rc2 root lane
untouched until a demonstrated dependency benefit warrants migration.
Do not claim any Tau Ceti-backed theorem is verified merely because root
CI succeeds. No registry or upstream submission is authorized here.
