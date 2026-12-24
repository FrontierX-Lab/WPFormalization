# Vendored Jordan–Schönflies proof

These 128 Lean files are the exact upstream import closure of
`Schoenflies.JordanSchoenflies` at commit
`05a43d29cde026618777db3d4e4316204ccca237` of
<https://github.com/alonamaloh/schoenflies-lean>.

The original copyright headers and Apache-2.0 [LICENSE](LICENSE) are retained.
The pinned upstream tree contains no `NOTICE` file. Comparator challenges,
upstream project configuration, generated files and compiled artifacts are
excluded.

[UPSTREAM.json](UPSTREAM.json) records the source path, original Git blob and
SHA256, local SHA256, import relocation, per-file changes, and tested versions.
The files now live under `Vendor.PlanarJordan`. Their recorded import spellings
still resolve through the compatibility modules at the original paths.
The five compatibility adaptations preserve mathematical definitions and
statements; the upstream bridge predicate is renamed to avoid the current
Mathlib `Graph.IsBridge`, and the already existing Mathlib congruence theorem
for `denseSeq` is imported to prevent a duplicate generated declaration.

Verify every source file and the complete import closure, without network access:

```bash
python3 scripts/check_planar_jordan_vendor.py
```

The checker reverses the documented changes and verifies the original byte
hashes. Pass `--upstream PATH` to compare with a pristine checkout. The project
wrappers remain available through `WPFormalization.Topology.PlanarJordan` and
`WPFormalization.Topology.PlanarJordanBridge` imports.
