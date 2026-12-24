import VersoBlueprint
import WPFormalization.Topology.Crosscut.UnitDiskCrossing
import WPFormalization.Topology.PlanarRegions
import WPFormalization.Topology.PlanarJordan
import WPFormalization.Topology.PlanarPuncturedDisk

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "S2-PLANAR-JORDAN · Exact planar extension" =>

The target is the original TOP-PLANAR-JORDAN interface. The full necessary upstream
proof closure is vendored at a pinned commit, with Apache licensing, per-file provenance
and reversible compatibility patches checked by the repository checker.

:::theorem "s2:jordan:upstream" (lean := "Schoenflies.jordan_schoenflies_of_homeomorph")
The upstream theorem extends a homeomorphism between two Jordan curves to the entire
Euclidean plane. Its current-toolchain import closure and transitive axioms are audited.
:::

:::theorem "s2:jordan:bridge" (lean := "WP.Topology.PlanarJordanBridge.classics_of_jordan_schoenflies") (uses := "s2:jordan:upstream")
Transport the actual complex unit circle and a continuous injection of it into the
Euclidean-plane parametrized-curve statement, retaining the specified pointwise boundary map.
:::

:::theorem "s2:jordan:implementation" (lean := "WP.Topology.PlanarJordan.classics, WP.Topology.PlanarJordan.extend_circle") (uses := "s2:jordan:bridge")
Every continuous injective map from the complex unit circle extends to a homeomorphism
of the whole complex plane. The original interface is implemented without a new mathematical
premise. Later puncture, surface and geometric compatibility obligations remain separate.
:::

:::theorem "s2:jordan:punctured-disk" (lean := "WP.Topology.PuncturedDisk.punctured_disk")
For an arbitrary interior puncture of the original embedded closed disk, an actual
homeomorphism to circle times the nonnegative ray preserves the specified boundary
pointwise and satisfies the exact inner-range identity. The nested-annulus field is still open.
:::

:::theorem "s2:jordan:annulus" (lean := "WP.Topology.PlanarNestedAnnulus.nested_annulus") (uses := "s2:jordan:implementation")
For arbitrary original embedded disks with the inner closed disk contained in the outer
interior, the actual embedded annulus has exactly both specified boundary maps. Its range
is the outer closed disk minus the inner interior. Neither convexity, concentricity nor a
weaker boundary reparametrization is substituted for the original target.
:::

:::theorem "s2:jordan:regions" (lean := "WP.Topology.PlanarRegions.classics") (uses := "s2:jordan:annulus, s2:jordan:punctured-disk")
The proved nested-annulus and punctured-disk constructions inhabit the complete original
PlanarRegionClassics interface with no new premise. Downstream removal of the PC parameter
is checked separately in the Round 4 integration audit. Other surface geometry and short
curve interfaces remain independent obligations.
:::



:::theorem "s2:jordan:disk-crosscut" (lean := "WP.Topology.DiskCrosscut.unitDisk_crossing_upper_lower, WP.Topology.DiskCrosscut.unitDisk_crossing, WP.Topology.DiskCrosscut.closedUnitDisk_crossing") (uses := "s2:jordan:implementation")
An arbitrary continuous injective crosscut from -1 to 1 in the actual unit disk intersects any continuous disk path joining the opposite open semicircles. Both intersection parameters are strictly interior. The second path may self-intersect; no polygonality, smoothness, finite length or collar assumption is added.
:::

{blueprint_graph}
