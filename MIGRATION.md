# Resolving earlier module names

The [migration map](Catalog/module-migrations.json) takes an earlier Lean module name to its implementation. Replace the dots in the value with slashes and append `.lean`. For names beginning with `V3.Blueprint`, prepend `Archive/` because Lake uses a separate source root for those chapters.

Most files under [WPFormalization](WPFormalization) forward imports. The registered paths in [statement-registry.json](audit/statement-registry.json) preserve the earlier names. Use `python3 scripts/lookup.py 1.1` for the implementation and its applications.

| Earlier subject | Current sources |
| --- | --- |
| Basic data and checkpoint decoding | [Common](Common) |
| Shared analysis, geometry, probability and topology | [Math](Math) |
| Paper-specific definitions and proofs | [Papers/WP/Proof](Papers/WP/Proof) |
| Upstream libraries and local adaptations | [Vendor](Vendor/README.md) |
| Earlier blueprint chapters still imported by the project | [Archive/V3/Blueprint](Archive/V3/Blueprint) |
