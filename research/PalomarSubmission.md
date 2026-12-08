# Palomar submission package — Erdős 1168 (under_GCH)

Prepared 2026-12-07 for Sven's submit click at submit.palomar-registry.org.
Nothing here submits anything. The registry entry does not exist yet.

## What is being submitted

**One entry only: the GCH variant of Erdős 1168**, from `formalization.yaml`
(the repo's main entry file).

- **Repo / commit to submit:** `Svyable/erdos-1168` @ `0dab93e`
  ("Reduce #1168 to an exact sparse color-fiber criterion (#52)",
  2026-12-08). This is current `main`.
- **Toolchain:** `leanprover/lean4:v4.35.0-rc2` (`lean-toolchain`) — exactly
  Palomar's minimum supported release.
- **Entry file:** `formalization.yaml` (v0.4, parses; `sorry_count: 0`).
- **Comparator:** root `comparator.json`. It lists
  `Erdos1168.erdos_1168.variants.under_GCH` **first** among 14 theorems, with
  definitions `CardinalCountableColorRamsey` + `Cardinal.GCH`, permitted axioms
  exactly `{propext, Quot.sound, Classical.choice}`.
- **Theorem:** `Erdos1168.erdos_1168.variants.under_GCH`
  (`Solution.lean:71`, `#print axioms` at `Solution.lean:111`):
  under GCH, `¬ CardinalCountableColorRamsey (ℵ_ (ω + 1))`.
  `Solution.lean` contains zero `sorry`/`admit`. (`Challenge.lean` holds the
  statements with `sorry` stubs by design — the standard Palomar pattern;
  do not "fix" them.)
- **Also proved in the same entry** (same comparator): `under_local_power_eq`
  and `under_stick` — both `proved` in the yaml. The transversal threshold
  (`countable_transversal_iff`) is listed `in-progress` in this file and is
  **not** claimed as proved here.

## Verification state at 0dab93e (checked live 2026-12-08)

| Check | Result |
|---|---|
| `Verify Lean proof and Comparator` (push on `main`) | ✅ completed/success — run 47965301071, job `verify` (re-dispatched 2026-12-08 after the 30fec6b run was cancelled by the #52 merge) |
| `Focused directional transversal replay` (push on `main`) | ✅ completed/success at the same commit (run 47962640204) |
| `formalization.yaml` scope note | ✅ updated to cite 0dab93e + run 47965301071 (PR below) |
| NanoDa / con-ron (registry-side) | ⚠️ last passed at `14b3cdc`; re-verification at 0dab93e is pending at submit time — the yaml says so explicitly |
| Human maintainer / provenance review | ⚠️ still pending (yaml `review.notes`) — no external review asserted |

Note on CI noise: many workflow runs are currently queued repo-wide
(e.g. head `3a7fa09` on branch `research/blown-up-star-rectangles`, a PR
branch — not main). The two runs that matter for this submission are the
`main`-branch push runs at 0dab93e, and both are green.

## What must NOT be submitted

**`formalization-transversal.yaml` is a separate, candidate entry — do not
register it.** It describes "Directional cardinal thresholds for infinite
independent transversals" (local ZFC threshold results, not Erdős 1168
itself). Its own status block says: status
`"Candidate focused profile; mathematical priority, attribution and editorial
review pending"`, all five alignment statements `"candidate"`, and its scope
note requires "Fresh independent replay of this specific profile". It carries
no `sorry_count` field. Submitting it now would register an unreviewed,
un-replayed candidate as if it were a finished entry. Keep it out of the
registry until its replay + review gates pass.

At the submit form, confirm the uploaded/pointed-to file is
`formalization.yaml` (project name starts "Erdős Problem 1168: conditional
negative partition relations…"), **not** `formalization-transversal.yaml`
(project name starts "Directional cardinal thresholds…").

## Submission checklist for Sven's click

1. **Merge the yaml-refresh PR first** (see below) so the registry sees the
   0dab93e verification claim, not the stale 6d04951 one. After the merge,
   re-confirm `main` is still `0dab93e` (or note the new merge SHA and
   re-check that the verify workflow is green at it before submitting).
2. **Pre-submit green check** (run before clicking submit):
   ```
   gh api "repos/Svyable/erdos-1168/actions/runs?branch=main&per_page=5" \
     --jq '.workflow_runs[] | "\(.head_sha[0:7]) \(.name) \(.status)/\(.conclusion // "-")"'
   ```
   Expect `Verify Lean proof and Comparator` = `completed/success` at the
   commit being submitted.
3. **At submit.palomar-registry.org** (GitHub sign-in):
   - Repository: `Svyable/erdos-1168`, commit `0dab93e` (or the post-PR-merge main).
   - Entry file: `formalization.yaml`.
   - Comparator: root `comparator.json` (under_GCH first).
   - Toolchain: `v4.35.0-rc2`.
4. **After registration**, record the registry entry ID here and in
   `~/workspace/erdos-palomar/palomar-prep.md`; the formal-conjectures
   under_GCH port needs it as its `formal_proof` link, and the Thomas Bloom
   reply (prep at `~/workspace/erdos-palomar/palomar-prep.md`) needs both the
   1218 and 1168 entry links before it goes out.
5. **Do not submit** the transversal entry, and do not claim the unconditional
   ZFC 1168 problem (open) or the Erdős 1218 corrected triple relation.

## Remaining blockers for the click

- **None structural.** Only the two ⚠️ items above: NanoDa/con-ron
  re-verification at the new commit (registry-side, happens around
  submission) and the pending human/provenance review.
- The yaml-refresh PR (below) must be merged first; it is yaml-only, no Lean
  content changes.

## Yaml-refresh PR

Branch `research/palomar-yaml-refresh-0dab93e`, PR:
https://github.com/Svyable/erdos-1168/pull/63 (commit `b3ce40b`).
Changes only `formalization.yaml` and `research/PalomarSubmission.md`:
status scope now cites the 0dab93e Lean+Comparator pass (run 47965301071)
and keeps the 14b3cdc NanoDa/con-ron claim as the last registry-side pass;
review notes now record standalone CI passed at 0dab93e. (Replaces PR #60,
which refreshed the claim to 6d04951.)
