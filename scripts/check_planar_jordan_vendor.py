#!/usr/bin/env python3
"""Verify the vendored Jordan–Schönflies source closure and reversible changes."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
VENDOR = ROOT / "Vendor/PlanarJordan"
REVISION = "05a43d29cde026618777db3d4e4316204ccca237"
CANONICAL_PREFIX = "Vendor.PlanarJordan."
SOURCE_IMPORT_PREFIX = "WPFormalization.Topology.PlanarJordanVendor."


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check(upstream: Path | None = None) -> dict:
    manifest = json.loads((VENDOR / "UPSTREAM.json").read_text())
    require(manifest["schemaVersion"] == 1, "Unsupported provenance schema")
    require(manifest["revision"] == REVISION, "Unexpected upstream revision")
    require(manifest["canonicalModulePrefix"] == CANONICAL_PREFIX, "Unexpected module location")
    require(manifest["modulePrefix"] == SOURCE_IMPORT_PREFIX, "Unexpected source import prefix")
    require(manifest["repository"] == "https://github.com/alonamaloh/schoenflies-lean",
            "Unexpected upstream repository")
    patches = {p["id"]: p for p in manifest["patches"]}
    require(len(patches) == len(manifest["patches"]), "Duplicate patch ID")
    originals: dict[str, str] = {}
    local_paths: set[Path] = set()
    seen_patches: set[str] = set()
    for entry in manifest["files"]:
        local = ROOT / entry["localPath"]
        require(local.resolve().is_relative_to(VENDOR.resolve()), "Source escapes vendor tree")
        require(local not in local_paths, f"Duplicate source: {local}")
        local_paths.add(local)
        data = local.read_bytes()
        require(sha256(data) == entry["localSHA256"], f"Local hash mismatch: {local}")
        source = data.decode()
        notice = "\n" + manifest["localNotice"]
        require(source.count(notice) == 1, f"Missing adaptation notice: {local}")
        source = source.replace(notice, "", 1)
        source = re.sub(
            rf"(?m)^import {re.escape(SOURCE_IMPORT_PREFIX)}(Schoenflies(?:\.[A-Za-z0-9_]+)+)",
            r"import \1",
            source,
        )
        for patch_id in reversed(entry["patches"]):
            patch = patches[patch_id]
            require(patch["path"] == entry["upstreamPath"], f"Wrong patch target: {patch_id}")
            seen_patches.add(patch_id)
            for old, new, count in reversed(patch["replacements"]):
                require(source.count(new) == count, f"Patch count mismatch: {patch_id}")
                source = source.replace(new, old)
        original = source.encode()
        require(sha256(original) == entry["upstreamSHA256"],
                f"Reconstructed upstream hash mismatch: {local}")
        blob = hashlib.sha1(b"blob " + str(len(original)).encode() + b"\0" + original).hexdigest()
        require(blob == entry["upstreamGitBlob"], f"Upstream Git blob mismatch: {local}")
        if upstream is not None:
            require((upstream / entry["upstreamPath"]).read_bytes() == original,
                    f"Pristine checkout mismatch: {local}")
        module = entry["upstreamPath"].removesuffix(".lean").replace("/", ".")
        require(module not in originals, f"Duplicate upstream module: {module}")
        originals[module] = source
    require(seen_patches == set(patches), "Unused compatibility patch")
    require(set(VENDOR.rglob("*.lean")) == local_paths, "Unlisted or missing Lean source")
    for path in VENDOR.rglob("*"):
        require(path.suffix not in {".olean", ".ilean", ".c", ".o", ".so", ".trace"},
                f"Generated build artifact in vendor tree: {path}")
    seen: set[str] = set()

    def visit(module: str) -> None:
        if module in seen:
            return
        require(module in originals, f"Missing upstream dependency: {module}")
        seen.add(module)
        for line in originals[module].splitlines():
            if line.startswith("import "):
                for dep in line[7:].split():
                    if dep.startswith("Schoenflies."):
                        visit(dep)

    visit(manifest["targetModule"])
    require(seen == set(originals), "Vendored files exceed the exact required import closure")
    for entry in manifest["legalFiles"]:
        local = ROOT / entry["localPath"]
        require(local.resolve().is_relative_to(VENDOR.resolve()), "Legal file escapes vendor tree")
        data = local.read_bytes()
        require(sha256(data) == entry["sha256"], "Legal notice/license hash mismatch")
        if upstream is not None:
            require(data == (upstream / entry["upstreamPath"]).read_bytes(),
                    "Legal file differs from upstream")
    require(any(x["upstreamPath"] == "LICENSE" for x in manifest["legalFiles"]),
            "Upstream license is not retained")
    return {"revision": REVISION, "modules": len(originals), "patches": len(patches),
            "reversibleSourceHashes": "passed", "exactImportClosure": "passed",
            "pristineCheckoutComparison": upstream is not None}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="Optional pristine upstream checkout")
    args = parser.parse_args()
    print(json.dumps(check(args.upstream), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
