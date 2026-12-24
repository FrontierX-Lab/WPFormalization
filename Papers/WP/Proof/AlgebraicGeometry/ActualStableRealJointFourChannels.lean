import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFourShift
import Papers.WP.Proof.External.Classical.ActualPhysicalOrbifoldSeams

/-! Match the physical gap moments to the actual compact four-point intersection polynomial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory

local notation "r₃" => (show 2 < 2 * 0 + 3 from by decide)
local notation "r₄" => (show 2 < 2 * 0 + 4 from by decide)
local notation "d₄" => (![1,0,0,0] : Fin 4 → ℕ)


theorem four_polynomial_atlas (D : ∀ g n, DMClasses.{0} g n) (H : OnJointAtlas D)
    (L : Fin 4 → ℝ) :
    (∑ d ∈ WP.degreeTuples 0 4, geometricBracket (D 0 4) d *
      ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial)) =
      2 * Real.pi ^ 2 + ∑ j, L j ^ 2 / 2 := by
  rw [← physical_shifted_class_integral_eq_boundary_polynomial (D 0 4) r₄ L]
  exact four_shift_value D H L

theorem four_channel_polynomial (L : Fin 4 → ℝ) (hx : 0 ≤ L 0) :
    (∑ i : Fin 3, fourMarkedChannelMass (L 0) (L i.succ)).toReal =
      ∑ d ∈ WP.degreeTuples 0 4, geometricBracket (jointClasses smoothRepresentatives 0 4) d *
        ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial) := by
  rw [fourMarkedChannelMass_sum L hx,ENNReal.toReal_ofReal (by positivity)]
  exact (four_polynomial_atlas _ smooth_classes_atlas L).symm

theorem four_slice_integral (L : Fin 4 → ℝ) :
    sliceIntegral r₄ (smoothSlice r₄ L) =
      ∑ i : Fin 3, ∫ z in Set.Ioi (0 : ℝ), z * fourMarkedNormalizedGap (L 0) (L i.succ) z := by
  obtain ⟨w,c,h⟩ := smooth_classes_atlas 0 4 r₄
  rw [fourMarkedNormalizedGap_sum_firstMoments,← four_polynomial_atlas _ smooth_classes_atlas L,h,
    classesFromCusp_eq r₄ w (smoothCusp r₄) c (smoothCuspLaw r₄)]
  exact slice_polynomial r₄ _ _ (smoothCuspLaw r₄) L (smoothSliceLaw r₄ L)

theorem four_volume_iff (L : Fin 4 → ℝ) (hL : ∀ i, 0 ≤ L i) :
    ((actualWPModuliMeasure 0 4 L Set.univ).toReal =
      ∑ d ∈ WP.degreeTuples 0 4, geometricBracket (jointClasses smoothRepresentatives 0 4) d *
        ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial)) ↔
      actualWPStableMeasure 0 4 r₄ L hL Set.univ =
        ∑ i : Fin 3, fourMarkedChannelMass (L 0) (L i.succ) := by
  have h := map_actualWPStableModuliEquiv 0 4 L r₄ hL
  rw [← four_channel_polynomial L (hL 0),← h,Measure.map_apply
    (actualWPStableModuliEquiv 0 4 L r₄ hL).measurable MeasurableSet.univ,Set.preimage_univ]
  apply ENNReal.toReal_eq_toReal_iff' (actualWPModuliMeasure_finite 0 4 L r₄ hL)
  rw [fourMarkedChannelMass_sum L (hL 0)]
  exact ENNReal.ofReal_ne_top

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
