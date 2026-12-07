#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Use the release's manifest, not a separately chosen Mathlib version.
# Loading the locked workspace materializes missing dependency checkouts.
# Do not resolve floating revisions with lake update.
test -f lake-manifest.json
lake env lean --version
python3 verify-pins.py
# Default: build only the import closure of the selected modules.
# Optional official cache for a machine with enough disk, never required.
if [[ "${TAUCETI_FULL_CACHE:-0}" == 1 ]]; then
  lake cache get --service tauceti --repo TauCetiProject/TauCeti --package TauCeti
fi
lake build
lake env lean TauCetiPilot.lean | tee smoke-audit.txt
python3 - <<'PY'
import pathlib, re
s = pathlib.Path("smoke-audit.txt").read_text()
expected = {
    "TauCeti.mk_le_aleph_one_mul_of_mk_preimage_le",
    "TauCeti.mk_le_aleph_one_of_countable_preimage",
    "TauCeti.countable_iff_exists_lt_omega_one_forall_lt",
    "TauCeti.Ordinal.lift_iSup",
    "TauCeti.boundedRankOn_sUnion_iff",
}
matches = re.findall(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", s, re.S)
assert len(matches) == len(expected) and {n for n, _ in matches} == expected, s
for name, axioms in matches:
    assert {x.strip() for x in axioms.split(",") if x.strip()} <= {
        "propext", "Classical.choice", "Quot.sound"
    }, (name, axioms)
print("All selected declarations satisfy the standard axiom allowlist.")
PY
