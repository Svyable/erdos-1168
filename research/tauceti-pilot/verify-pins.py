#!/usr/bin/env python3
"""Fail closed on version drift, unexpected packages, or checkout mismatch."""
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parent
pins = json.loads((root / "release-pins.json").read_text())
assert (root / "lean-toolchain").read_text().strip() == pins["leanToolchain"]
manifest = json.loads((root / "lake-manifest.json").read_text())
expected = {p["name"]: p["rev"] for p in pins["packages"]}
actual = {p["name"]: p["rev"] for p in manifest["packages"]}
assert len(expected) == len(pins["packages"])
assert len(actual) == len(manifest["packages"])
assert actual == expected, f"dependency drift: expected {expected}; found {actual}"
for name, revision in expected.items():
    pkg = root / ".lake" / "packages" / name
    checked_out = subprocess.check_output(
        ["git", "-C", str(pkg), "rev-parse", "HEAD"], text=True
    ).strip()
    assert checked_out == revision, f"{name}: checkout differs from pin"
print("All release and transitive dependency pins match.")
