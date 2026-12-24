# Vendored Lean sources

The Lake target `Vendor` builds these source families and their dependencies. Each family's Apache 2.0 license accompanies its source. The original imports still resolve through compatibility modules in the mapped locations. [Migration map](../Catalog/module-migrations.json)

| Family | Source and local adaptations |
|---|---|
| `Birkhoff` | Ergodic averages and the pointwise ergodic proof. Each source header gives the upstream repository and revision. [License](Birkhoff/LICENSE) |
| `Luzin` | Universal measurability for finite Borel measures, adapted from Daniel Lyng's Econlib. The source header records the revision and scope. [Source](Luzin/AnalyticNullMeasurable.lean) · [License](Luzin/LICENSE) |
| `StandardWiener` | Brownian motion and projective extension dependencies. [Port and sources](StandardWiener/README.md) · [License](StandardWiener/LICENSE) |
| `PlanarJordan` | Exact upstream import closure of Jordan–Schönflies, with five recorded compatibility adaptations. [Provenance](PlanarJordan/UPSTREAM.json) · [License](PlanarJordan/LICENSE) |
| `SurfaceClassification` | Finite surface classification core and pinned compatibility changes. [Provenance](SurfaceClassification/UPSTREAM.json) · [Patch](SurfaceClassification/compat.patch) · [License](SurfaceClassification/LICENSE) |
| `RiemannMapping` | Biholomorphic mapping of simply connected proper plane domains to the unit disk. [Provenance](RiemannMapping/UPSTREAM.json) · [License](RiemannMapping/LICENSE) |
| `HurewiczDegreeOne` | Based loop classes spanning actual rational singular homology in degree one. [Provenance](HurewiczDegreeOne/UPSTREAM.json) · [License](HurewiczDegreeOne/LICENSE) |
| `SmoothODE` | Smooth local flows for the original geodesic spray. [Provenance](SmoothODE/UPSTREAM.json) · [License](SmoothODE/LICENSE) |
| `EllipticPdes` | Translation estimates and Fréchet–Kolmogorov compactness for the original weak form. [Provenance](EllipticPdes/UPSTREAM.json) · [License](EllipticPdes/LICENSE) |
| `BorsukUlam` | Grid simplices, Tucker's lemma and Borsuk–Ulam. [Source and changes](BorsukUlam/NOTICE) · [License](BorsukUlam/LICENSE) |
| `Uniformization` | Surface uniformization and its analytic dependencies. [Provenance](Uniformization/UPSTREAM.json) · [License](Uniformization/LICENSE) |

Run `python3 scripts/check_planar_jordan_vendor.py` to verify the local hashes and reconstruct the original Jordan–Schönflies source closure.
