# Tau Ceti isolated compatibility pilot

This subproject is an optional research environment, not a migration of
the main Erdős 1168 proof package. It uses the audited tagged release
[v4.37.0-rc1](https://github.com/TauCetiProject/TauCeti/releases/tag/v4.37.0-rc1),
tagged 2026-11-20, commit `e0e414ce57522ba17560057ad0d7f2edab91bf0c`. The release
[manifest](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/lake-manifest.json)
pins Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The
pilot takes all nine transitive pins directly from that manifest, plus
the resolved release commit. No independent Mathlib requirement is added.
See the official [downstream instructions](https://taucetiproject.org/#use-it-from-lean).

Run from the repository root:

    bash research/tauceti-pilot/verify-smoke.sh

Lake generates the child project's manifest when absent; the script
rejects drift in all ten revisions and actual git checkouts before
building any selected mathematical module. Retain the generated manifest
after a successful run. A full-library cache is deliberately optional
because the tagged tree has tens of thousands of entries. To opt in,
configure the official Lake cache service in a local config as documented
by Tau Ceti, then set TAUCETI_FULL_CACHE=1. Do not fall back to a floating
main revision or silently loosen the pin check.

## What to investigate

- Cardinal/AlephOne: countable-rank fibre bounds, useful for countable
  signature strata and small-family arguments.
- Ordinal/Family: bounded-supremum universe lifting, useful for
  universe-general cardinal/ordinal proofs.
- Ordinal/RankBounds: rank-smallness closed under countable unions,
  potentially useful for stratification and fusion arguments.
- Descriptive/SmallFamily/WitnessExtension: analytic witness extension;
  investigate only if the problem actually reduces to its hypotheses.

The tagged source path inventory has no obvious direct PCF, localization
slalom, Knaster or independent-transversal module. This is a path-level
survey, not a comprehensive theorem-search result. None of these imports
has yet been shown to simplify the existing exact directional thresholds.

## Gates

1. Targeted import build, exact pin check, named axiom audit.
2. Benchmark one real existing proof on the new toolchain against a
   Mathlib-only baseline before expanding dependencies. Measure build
   time, disk and proof changes; don't infer improvement from library size.
3. Only adopt specific reusable modules where they remove a real proof
   bottleneck. Keep independently restated Challenge modules Mathlib-only
   whenever possible; evaluate Palomar compatibility separately.
4. Preserve the existing root toolchain, manifest, CI and proof targets.
   Never submit a new dependency version to a registry without a fresh
   exact-revision replay.

The probe is not a mathematical result or a verified portability claim.
No upstream contribution, worker fleet, paid model use, or registry
submission is authorized by this pilot.
