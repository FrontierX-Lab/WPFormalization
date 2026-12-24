"""Verify the WP v5 source release and recorded results. Python 3.9+, no dependencies."""

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
TARGETS_SHA256 = "32fddabc85f97cec928ac49c5f6da844af93fe5272eb7b5c4e4f111bae6e1e49"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def local_file(name):
    # Reject absolute paths, alternate separators, traversal and symlink components.
    path = ROOT
    for part in name.split("/"):
        require(re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.-]*", part), f"Unsafe path: {name}")
        path = path / part
        require(not path.is_symlink(), f"Symlink in path: {name}")
    require(path.is_file(), f"Missing regular file: {name}")
    return path


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def audit(name):
    data = local_file(f"audit/{name}.json").read_text(encoding="utf-8")
    return json.loads(data, object_pairs_hook=unique_keys)


def sources():
    hashes = {}
    manifest = local_file("audit/sources.sha256").read_text(encoding="ascii")
    for line in manifest.splitlines():
        digest, sep, name = line.partition("  ")
        require(sep and re.fullmatch(r"[0-9a-f]{64}", digest), f"Bad manifest line: {line}")
        require(name not in hashes, f"Duplicate source: {name}")
        actual = hashlib.sha256(local_file(name).read_bytes()).hexdigest()
        require(actual == digest, f"SHA-256 mismatch: {name}")
        hashes[name] = actual
    require(len(hashes) == 47266, "Expected 47,266 source entries")
    require({"lakefile.toml", "lake-manifest.json", "lean-toolchain"} <= hashes.keys(),
            "Missing Lake or Lean configuration")

    inputs = audit("proof-inputs")
    require(len(inputs) == 7 and set(inputs) == {
        f for f in hashes if f.endswith(".checkpoint.json")
    }, "Expected seven checkpoint files")
    for name, info in inputs.items():
        importer = name.removesuffix(".checkpoint.json") + ".lean"
        require(info["importer"] == importer and hashes[importer] == info["sourceSha256"]
                and hashes[name] == info["sha256"], f"Checkpoint binding mismatch: {name}")
        marker = f'include_str "{Path(name).name}"'
        require(marker in (ROOT / importer).read_text(encoding="utf-8"),
                f"Checkpoint include missing: {importer}")
    return hashes


def check_registry(hashes):
    g2 = audit("g2")
    require(g2["gate"] == "G2" and g2["gate_passed"] is True
            and g2["registry_valid"] is True and g2["errors"] == []
            and g2["gate_failures"] == [], "Recorded G2 check failed")
    require(g2["counts"] == dict(targets=1016, edges=3753, declarations=1830,
                                 external_inputs=101, obligations=138), "G2 counts differ")
    require(len(audit("dependency-graph")["edges"]) == 3753, "Wrong graph size")
    obligations = audit("obligations")["obligations"]
    require(len(obligations) == len({o["id"] for o in obligations}) == 138
            and sum(o["type"] == "EXT" for o in obligations) == 101
            and all(o["status"] == "resolved" for o in obligations), "Check obligations")

    # Only the paper_new rows are in the G2 contribution scope.
    rows = audit("targets")["targets"]
    paper = [t for t in rows if t["category"] == "paper_new"]
    require(len(rows) == len({t["id"] for t in rows}) == 1016 and len(paper) == 689,
            "Wrong target counts")
    require(all(t["status"] == "VERIFIED" and t["declarations"] for t in paper),
            "Unverified or unbound paper target")
    registry = audit("statement-registry")["declarations"]
    require({(t["id"], n) for t in paper for n in t["declarations"]} ==
            {(i, d["lean_name"]) for d in registry for i in d["target_ids"]},
            "Target and declaration links differ")

    report = audit("axioms")
    details = report["details"]
    require(len(registry) == len(details) == report["declarations_checked"] == 1830
            and {d["lean_name"] for d in registry} == set(details),
            "Expected 1,830 distinct audited declarations")
    for key in ("sorry_axiom_decls", "custom_axiom_decls", "failed_decls"):
        require(report[key] == [], f"Nonempty axiom failure list: {key}")
    for decl in registry:
        name = decl["lean_name"]
        item = details[name]
        path = decl["module"].replace(".", "/") + ".lean"
        require(item["module"] == decl["module"] and decl["file"] == path and path in hashes,
                f"Missing or inconsistent module: {name}")
        require(decl["has_sorry"] is False and item["ok"] is True
                and item["has_sorry_ax"] is False and item["custom_axioms"] == []
                and isinstance(item["axioms"], list) and set(item["axioms"]) <= ALLOWED_AXIOMS,
                f"Unsafe recorded axioms: {name}")

    decl_locations = audit("declaration-locations")
    require(set(decl_locations) == {n for t in rows for n in t["declarations"]},
            "Declaration index differs")
    for name, ref in decl_locations.items():
        if ref.startswith("Mathlib/"):
            require(re.fullmatch(r"Mathlib/(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.lean", ref)
                    and name not in details, f"Unexpected library path: {ref}")
        else:
            check_location(name, ref, hashes)

    locations = audit("application-locations")
    require(len(locations) == 774 and set(locations) ==
            {n for t in rows for n in t.get("applications", [])}, "Application list differs")
    for name, ref in locations.items():
        check_location(name, ref, hashes)


def check_location(name, ref, hashes):
    path, _, line = ref.partition("#L")
    require(path in hashes and path.endswith(".lean") and re.fullmatch(r"[1-9][0-9]*", line),
            f"Invalid source reference: {ref}")
    lines = (ROOT / path).read_text(encoding="utf-8").splitlines()
    require(int(line) <= len(lines) and name.rsplit(".", 1)[-1] in lines[int(line) - 1],
            f"Declaration missing: {name} at {ref}")


def build_targets():
    data = local_file("audit/build-targets.txt").read_bytes()
    require(hashlib.sha256(data).hexdigest() == TARGETS_SHA256, "Build target digest differs")
    targets = data.decode("ascii").splitlines()
    require(len(targets) == len(set(targets)) == 1062, "Expected 1,062 unique build targets")
    for target in targets:
        require(re.fullmatch(r"\+?[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", target),
                f"Invalid Lake target: {target}")
    return targets


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--build", action="store_true",
                        help="also run lake build with all original targets")
    args = parser.parse_args()
    hashes = sources()
    check_registry(hashes)
    targets = build_targets()
    print(f"Static checks passed: {len(hashes):,} files, 7 checkpoints, {len(targets):,} build targets.")
    print("Recorded G2 passed: 689 paper contributions among 1,016 targets, 138 resolved obligations.")
    print("Checked 1,830 recorded axiom lists and 774 application locations.")
    if args.build:
        subprocess.run(["lake", "build", *targets], cwd=ROOT, check=True)
    else:
        print("Lean was not run. Use --build for a full Lake build.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        sys.exit(f"Release check failed: {error}")
