# Focused directional transversal intake

This profile selects the five local equivalences in the existing Challenge
and Solution, independently restated in TransversalChallenge.lean.
It does not amend the existing comparator.json or the primary metadata.

- Repository revision used for statement extraction: 755195c8819529d1739c8d61007393533090af93
- Comparator path: comparator-transversal.json
- Metadata path: formalization-transversal.yaml
- Statement module: TransversalChallenge
- Proof module: Solution (existing transitive imports; only selected targets)
- Toolchain: Lean 4.35.0-rc2
- Verification: new focused workflow must pass on the exact submitted SHA.
  Historical CI is evidence for earlier scopes, not for this new profile.
- Registry: no entry or submission claimed; validate current policy and
  metadata against exact public commit before an authorized submission.

For a mathematically literate reader, the main value is the directional
separation of sharp infinite-cardinal thresholds. The backward-only result
here concerns at most μ well-ordered blocks; the new forward result concerns
exactly θ blocks indexed by the initial ordinal of θ. Do not combine the
quantifiers, or imply this profile verifies the active backward-only
research for arbitrary θ. The five selected results do not address the
positive monochromatic triangle obstruction of the original Erdős problem.
The source notes are used as the conservative source-based presentation;
no original-priority or author endorsement is declared.

The selected profile avoids mixing conditional classical partition
relations and localization with the transversal paper. Reuse the existing
proof code rather than fork or duplicate it. A specialist should compare
the exact hypotheses to the classical free-set and independent-transversal
literature; research interest and novelty have not been established by CI.
