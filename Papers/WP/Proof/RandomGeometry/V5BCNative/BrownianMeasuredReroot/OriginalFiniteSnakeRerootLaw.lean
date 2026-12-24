import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalNormalizedContourPathLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteSnakeRerootKernel

/-! Fixed-time rerooting and independent uniform roots on the original
normalized finite Brownian snake. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

/-- Fixed-time rerooting preserves the original joint lifetime and label
law on the two continuous path spaces. -/
theorem normalizedFiniteSnakeLaw_recode_law (r : I) :
    normalizedFiniteSnakeLaw.toMeasure.map (recodeUnitFiniteSnake r) =
      normalizedFiniteSnakeLaw.toMeasure :=
  normalizedFiniteSnakeLaw_recode_of_radialBridge_law r
    (normalizedExcursionRadialBridgeLaw_recode_law r)

/-- The original fixed-time contour reroot relation holds directly for
the normalized finite Brownian snake and its original chain metric. -/
theorem originalNormalizedFiniteContourReroot :
    OriginalFiniteContourReroot normalizedFiniteSnakeLaw.toMeasure :=
  originalFiniteContourReroot_of_normalizedRadialBridge_law
    normalizedExcursionRadialBridgeLaw_recode_law

/-- The original measured distance matrices agree for the original root
and an independent uniform root, with all auxiliary volume marks kept. -/
theorem originalNormalizedFiniteRerootMatrices :
    OriginalFiniteRerootMatrices normalizedFiniteSnakeLaw.toMeasure :=
  originalFiniteRerootMatrices_of_contour_reroot _
    originalNormalizedFiniteContourReroot

end WP.V5.Brownian.MeasuredReroot
