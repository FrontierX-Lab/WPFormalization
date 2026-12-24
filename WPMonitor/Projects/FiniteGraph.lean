import VersoBlueprint
import WPFormalization.Topology.FiniteGraphFundamentalGroup

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "S2-FINITE-GRAPH · Actual fundamental group" =>

The original finite one-dimensional CW space and its actual topological fundamental group are retained.

:::theorem "s2:graph:actual-pi1" (lean := "WP.Topology.FiniteGraphPI1.generators, WP.Topology.FiniteGraphPI1.classics")
For every original finite connected Hausdorff one-dimensional CW space and every basepoint, explicit edge loops generate the genuine fundamental group with cardinality at most the number of 1-cells. Zero-edge and loop-edge cases are included. The complete original interface is implemented; FG consumer elimination is checked separately against exact specialized original types.
:::

{blueprint_graph}
