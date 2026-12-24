import Math.Topology.RationalHomologyHomotopyEquiv
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Algebra.Group.TypeTags.Hom

noncomputable section
namespace WP.V5.Stage1.CoreGenerator

/-- Proposed ordinary degree-one Hurewicz corollary only. This definition
does not assert its inhabitance and introduces no admission. It is about
the actual rational singular homology and actual fundamental group. -/
def RationalDegreeOneLoopSpanTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (x : X),
    ∃ h : FundamentalGroup X x →* Multiplicative (WP.Topology.RationalHomology.group X 1),
      Submodule.span ℚ (Set.range (fun g => (h g).toAdd)) = ⊤

end WP.V5.Stage1.CoreGenerator
