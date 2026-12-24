import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Classical
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.CoreInvariance

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FGCore
open Set WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (l : SL2Lift Γ) (hfg : Γ.FG) (hnc : ¬IsCyclic Γ)
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l

/-- Actual quotient/model/metric/area constructor. The independent ordinary
input supplies only its three explicit core geometry facts. -/
def coreSurface : QuotientSurface :=
  ConvexDomain.quotientSurface l.group (CoreCover.coreDomain Γ) (core_invariant Γ l)
    (CoreCover.coreDomain_closed Γ) (CoreCover.coreDomain_convex Γ)
    (Classical.finitelyGenerated_core_geometry Γ l hfg hnc).1
    (Classical.finitelyGenerated_core_geometry Γ l hfg hnc).2.1
    (Classical.finitelyGenerated_core_geometry Γ l hfg hnc).2.2

@[simp] theorem coreSurface_domain : (coreSurface Γ l hfg hnc).domain = CoreCover.coreDomain Γ := rfl

@[simp] theorem coreSurface_group : (coreSurface Γ l hfg hnc).Γ = PrimitiveAxisBridge.DeckGroup l.group := rfl

@[simp] theorem coreSurface_point :
    (coreSurface Γ l hfg hnc).Point = ConvexDomain.Space l.group (CoreCover.coreDomain Γ) := rfl

@[simp] theorem coreSurface_area :
    (coreSurface Γ l hfg hnc).area = ConvexDomain.canonicalArea l.group (CoreCover.coreDomain Γ) := rfl

theorem coreSurface_projection (x : ℍ) (hx : x ∈ CoreCover.coreDomain Γ) :
    ((coreSurface Γ l hfg hnc).project x).val = OrbitSurface.projection l.group x :=
  ConvexDomain.quotientSurface_projection_value _ _ _ _ _ _ _ _ x hx

end WP.V5.Stage1.FGCore
