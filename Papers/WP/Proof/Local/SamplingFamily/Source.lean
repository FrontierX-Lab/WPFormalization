import Papers.WP.Proof.Local.SamplingFamily.Law

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe v w
open Set MeasureTheory
namespace WP.V5.Local.SamplingFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.Joint WP.External WP.External.HyperbolicPacking

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} Ppsi}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A}

/-- Existing SourceBundle.measurableGroup already fixes the SAME actual
group. Subtyping to its proved cofinite locus adds no family assumption. -/
theorem measurable_sourceCofiniteGroup (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) : Measurable (B.cofiniteGroup g n hs) := by
  apply Measurable.subtype_mk
  exact (B.measurableGroup g n hs).subtype_mk

/-- BOTH original sampling measurability fields are genuine conclusions on
the original source bundle. There is no new FN-family or statistical field,
no altered source object, and no freely supplied configuration law. -/
theorem primitiveSamplingMeasurability (B : SourceBundle A hcomplete) :
    PrimitiveSamplingMeasurability B where
  frame := SamplingBorel.measurable_frameConfiguration
  family g n hs R :=
    (measurable_surfaceConfigurationLaw R).comp (measurable_sourceCofiniteGroup B g n hs)

end WP.V5.Local.SamplingFamily
