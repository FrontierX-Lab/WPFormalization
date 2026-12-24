import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicStraighteningTraceData

/-! Deferred classical arclength identifications for one actual smooth simple
closed curve. Burago–Burago–Ivanov, *A Course in Metric Geometry*, Theorems
2.6.2 and 2.7.6, give normalized Hausdorff length and integral of metric
speed. The former applies to the two simple arcs of the loop, whose meeting
endpoints have zero Hausdorff length. The actual covering is locally
isometric, and the metric speeds are the Fermi and logarithmic-height
speeds for the original Poincaré metric. DOI: 10.1090/gsm/033. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal MatrixGroups Manifold Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut FreeLoops
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

/-- The classical single-curve arclength identifications, in the physical
metric and in either coordinate cover. -/
def StraighteningArclength (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) : Prop :=
  ∀ (f : ClosedLoop (Space Γ C)), f.Simple → smoothClosedLoop Γ C f →
    (f.length = (Measure.hausdorffMeasure 1 : Measure (Space Γ C)) f.trace) ∧
      ∀ (trace : StraighteningTrace) (A : SL(2, ℝ)),
        (∀ t : unitInterval, OrbitSurface.projection Γ (A • trace.initialPoint t.val) =
          (f.map t).val) →
          trace.originalSpeedIntegral = f.length.toReal

end WP.Spectral.RelativeGeodesic
