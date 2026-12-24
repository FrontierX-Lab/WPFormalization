import Papers.WP.Proof.Geometry.ActualFilledNormal.ObservedFilledWindow
import Papers.WP.Proof.Geometry.ActualFilledNormal.LocalAtlasMeasure
import Papers.WP.Proof.Geometry.ActualFilledWeightArea.Whole

/-! Exact locality of the original filled measured ball after retaining a
sufficiently large old measured observation and the original shallow roots. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspDisk WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry

/-- One deterministic old observation radius works for all actual filled
surfaces and all old roots below the same fixed depth. Equality of the
original old measured balls implies equality of the original new measured
balls, even when the old observation reverses orientation. -/
theorem actual_filled_ball_measured_isometry_from_large_old_observations
    (R : ℝ≥0) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (Γ Δ : SurfaceGroup) (n m : ℕ) (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m),
      letI : DiscreteTopology C.lift.group := C.discrete
      letI : IsCancelSMul C.lift.group ℍ := C.free
      letI : DiscreteTopology D.lift.group := D.discrete
      letI : IsCancelSMul D.lift.group ℍ := D.free
      ∀ (o p : ℍ) (r : ℝ) (_hr : r₀ ≤ r),
        OrbitSurface.projection C.lift.group o ∈ rootDepthCore C τ →
        OrbitSurface.projection D.lift.group p ∈ rootDepthCore D τ →
        ∀ F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
          AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r,
          (∀ hr₀ : 0 ≤ r, F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr₀) =
            ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr₀) →
          (actualOldClosedBallArea C o r).map F = actualOldClosedBallArea D p r →
          RootedMeasuredIsometry
            (closedBallSpace (sourcePointed C (oldPoint C.lift.group (OrbitSurface.projection C.lift.group o))).toPointedMeasured R)
            (closedBallSpace (sourcePointed D (oldPoint D.lift.group (OrbitSurface.projection D.lift.group p))).toPointedMeasured R) := by
  obtain ⟨D₀,C₁,hD₀,hC₁,hCover⟩ := actual_filled_buffer_inside_shallow_old_window
  let W := τ + C₁*((R:ℝ)+D₀+1)
  have hPos : 0 < W := by dsimp only [W]; positivity
  let η := max (τ+W) (Real.log (uniformHeight normInnerCut) - Real.log (uniformHeight fillCut))
  have hη : 0 ≤ η := (add_nonneg hτ hPos.le).trans (le_max_left _ _)
  let b := 2*W + τ + η + capCircumference * Real.exp η
  let r₀ := max (W+1) (b+1)
  have hr₀Pos : 0 < r₀ := (by linarith : 0 < W+1).trans_le (le_max_left _ _)
  refine ⟨r₀,hr₀Pos,?_⟩
  intro Γ Δ n m C D
  let := C.discrete
  let := C.free
  let := D.discrete
  let := D.free
  intro o p r hr ho hp F hF hOld
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  let : MeasurableSpace (FilledPoint D.lift.group) := borel _
  have hrPos := hr₀Pos.trans_le hr
  have hW₁ : W+1 ≤ r := (le_max_left _ _).trans hr
  have hSeam : b < r := (lt_add_of_pos_right _ zero_lt_one).trans_le ((le_max_right _ _).trans hr)
  have hDeck : W + normInnerCut < r := by linarith [normInnerCut_le_outer]
  obtain ⟨e,hRoot,hInC,hInD,hFC,hFD,hA⟩ := actual_observed_old_window_glues_filling C D hrPos hPos
    (by linarith : W+1/4 ≤ r) F (hF hrPos.le) hOld ho hp hη (le_max_left _ _) (le_max_right _ _) hDeck hSeam
  let x := oldPoint C.lift.group (OrbitSurface.projection C.lift.group o)
  let y := oldPoint D.lift.group (OrbitSurface.projection D.lift.group p)
  have hBufC := (hCover Γ n C (OrbitSurface.projection C.lift.group o) τ R hτ R.coe_nonneg ho).trans hInC
  have hBufD := (hCover Δ m D (OrbitSurface.projection D.lift.group p) τ R hτ R.coe_nonneg hp).trans hInD
  apply filled_atlas_closedBall_measured_isometry_of_buffers C D x y e hRoot hFC hFD R
    (show (0:ℝ) < 1 from zero_lt_one) hBufC hBufD
  change ((areaMeasure (actualWeight C)).restrict e.source).map e = (areaMeasure (actualWeight D)).restrict e.target
  rw [actual_weight_area_eq_modified_measure C,actual_weight_area_eq_modified_measure D]
  exact hA

end WP.V5.Spectral.ActualFilledNormal
