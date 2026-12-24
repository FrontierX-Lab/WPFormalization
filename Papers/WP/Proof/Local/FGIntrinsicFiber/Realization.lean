import Papers.WP.Proof.Local.IntrinsicFiber.RealBound
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Actual
import Papers.WP.Proof.Local.NativeCoreDeck.FiniteCut
import Papers.WP.Proof.Local.CoreSL.BoundaryFactory

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Local.FGIntrinsicFiber
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.NativeCoreDeck WP.V5.Local.CoreMarking
open WP.V5.Stage1 WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

variable (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
local instance : IsCancelSMul Gamma.val.group ℍ :=
  UniformPrimitiveProof.free_psl_of_discrete_torsionFree Gamma.val.group Gamma.property.2
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Gamma.val.group l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Gamma.val.group l

/-- The literal core quotient with its actual orbit metric, inherited area,
original group, and actual core domain. No cofinite complete-cover assumption. -/
def realizedCore (hgeo : LocallyGeodesicBoundary (CoreCover.coreDomain Gamma.val.group))
    (o : ℍ) (ho : o∈interior (CoreCover.coreDomain Gamma.val.group))
    (hf : OrbitSurface.area l.group (imageDomain l.group (CoreCover.coreDomain Gamma.val.group))≠⊤) :
    QuotientSurface :=
  quotientSurface l.group (CoreCover.coreDomain Gamma.val.group)
    (FGCore.core_invariant Gamma.val.group l) (CoreCover.coreDomain_closed Gamma.val.group)
    (CoreCover.coreDomain_convex Gamma.val.group) ⟨o,ho⟩ hgeo hf

variable (hgeo : LocallyGeodesicBoundary (CoreCover.coreDomain Gamma.val.group))
  (o : ℍ) (ho : o∈interior (CoreCover.coreDomain Gamma.val.group))
  (hB : IsCompact (boundary l.group (CoreCover.coreDomain Gamma.val.group)))
  (hf : OrbitSurface.area l.group (imageDomain l.group (CoreCover.coreDomain Gamma.val.group))≠⊤)

lemma realizedCore_domain : (realizedCore Gamma l hgeo o ho hf).domain=
    CoreCover.coreDomain Gamma.val.group := rfl

lemma realizedCore_sourceDeck : sourceDeck (realizedCore Gamma l hgeo o ho hf)=Gamma.val.group :=
  sourceDeck_eq_of_lift _ Gamma.val.group l rfl

lemma realizedCore_domain_source :
    (realizedCore Gamma l hgeo o ho hf).domain=
      CoreCover.coreDomain (sourceDeck (realizedCore Gamma l hgeo o ho hf)) := by
  rw [realizedCore_sourceDeck Gamma l hgeo o ho hf]
  rfl

lemma realizedCore_regularity : DeckRegularity (realizedCore Gamma l hgeo o ho hf) := by
  constructor
  · rw [realizedCore_sourceDeck Gamma l hgeo o ho hf];exact Gamma.property.1
  · rw [realizedCore_sourceDeck Gamma l hgeo o ho hf];exact Gamma.property.2

/-- The WHOLE actual source record is the literal finite seam cut of the
actual even double. Finite core area gives the finite-area double; it does not
make the original complete funnel extension finite-area. -/
lemma realizedCore_cutSurface :
    CoreDoubleSeam.cutSurface l.group (CoreCover.coreDomain Gamma.val.group)
      (FGCore.core_invariant Gamma.val.group l) (CoreCover.coreDomain_closed Gamma.val.group)
      (CoreCover.coreDomain_convex Gamma.val.group) hgeo o ho hB hf=
      realizedCore Gamma l hgeo o ho hf :=
  CoreDoubleSeam.cutSurface_eq l.group (CoreCover.coreDomain Gamma.val.group)
    (FGCore.core_invariant Gamma.val.group l) (CoreCover.coreDomain_closed Gamma.val.group)
    (CoreCover.coreDomain_convex Gamma.val.group) hgeo o ho hB hf

end WP.V5.Local.FGIntrinsicFiber
