import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBrownianPlanePublishedExcursion
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGActualLifetimeTripletDensity

/-! The original finite and proper Brownian-plane limits use the proved physical lifetime
triplet density, on the very same finite excursion and radial Wiener laws. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology unitInterval

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common WP.V5.Brownian WP.V5.Brownian.BC.Geometry WP.V5.Brownian.MeasuredReroot
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.AnalyticClosure
open WP.V5.Local WP.V5.Local.Joint WP.External WP.External.HyperbolicPacking WP.Probability.Wiener
open WP.V5.Brownian.BC.OriginalSourceFCLT

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {M : AmbientRealization H} {hc : CompleteAmbient M}

/-- The original raw finite height-label coding convergence on the canonical normalized snake. -/
def OriginalBC24RawCodingLimit : Prop :=
  let _ : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  let E (w : LifetimeLabelPaths) := originalBCContourHeightScale • w.1
  let Z (w : LifetimeLabelPaths) := (2*cWP) • w.2
  Tendsto (fun n : ℕ => (strictFiniteBCTreeProbability (n+1) (Nat.succ_pos n)).map
    (actualRawCodingObservation (n+1))) atTop
      (𝓝 (normalizedFiniteSnakeLaw.map (originalRawCodingLimit E Z)))

/-- The lifetime density in the original plane comparison is fully realized on the canonical
radial Wiener source and the actual finite normalized excursion, with its physical windows. -/
theorem actual_native_clgLifetimeTripletDensity :
    ClassicalCLGLifetimeTripletDensity actual_radialWiener_escapes :=
  actual_clgLifetimeTripletDensity actual_radialWiener_escapes

/-- The original Theorem 21.1 GHP/GP comparison uses the proved canonical lifetime density,
Wiener transience and interior excursion law. -/
theorem actual_Theorem21_1_of_BC24_and_native_lifetime_density
    (hReroot : OriginalFiniteContourReroot normalizedFiniteSnakeLaw.toMeasure)
    (hMinimum : PublishedBrownianMinimumDistanceLaw) (hBC24 : OriginalBC24RawCodingLimit) :
    type_of% (@actual_Theorem21_1_of_BC24_and_native_excursion P G H M hc
      actual_native_clgLifetimeTripletDensity hReroot hMinimum hBC24) :=
  @actual_Theorem21_1_of_BC24_and_native_excursion P G H M hc
    actual_native_clgLifetimeTripletDensity hReroot hMinimum hBC24

/-- The original Corollary 21.2 area-profile comparison uses the same proved canonical
lifetime density, Wiener transience and interior excursion on its unchanged input laws. -/
theorem actual_Corollary21_2_of_BC24_and_native_lifetime_density
    (hReroot : OriginalFiniteContourReroot normalizedFiniteSnakeLaw.toMeasure)
    (hMinimum : PublishedBrownianMinimumDistanceLaw) (hBC24 : OriginalBC24RawCodingLimit) :
    type_of% (@actual_Corollary21_2_of_BC24_and_native_excursion P G H M hc
      actual_native_clgLifetimeTripletDensity hReroot hMinimum hBC24) :=
  @actual_Corollary21_2_of_BC24_and_native_excursion P G H M hc
    actual_native_clgLifetimeTripletDensity hReroot hMinimum hBC24

end WP.V5.Brownian.BC.WPQStarClassCoupling
