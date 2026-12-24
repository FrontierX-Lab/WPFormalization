import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassObservedFilledWindow
import Papers.WP.Proof.Geometry.ActualFilledNormal.LocalAtlasMeasure

/-! Exact locality of the original filled measured ball after retaining a
sufficiently large old measured observation and the original shallow roots. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspDisk
open WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry

/-- One deterministic old observation radius works for all actual filled
surfaces and all old roots below the same fixed depth. Equality of the
original old measured balls implies equality of the original new measured
balls, even when the old observation reverses orientation. -/
theorem group_filled_ball_measured_isometry_from_large_old_observations
    (R : ℝ≥0) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (G H : Subgroup SL(2,ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]
        [DiscreteTopology H] [IsCancelSMul H ℍ],
      ∀ (o p : ℍ) (r : ℝ) (_hr : r₀ ≤ r),
        OrbitSurface.projection G o ∈ groupRootDepthCore G τ →
        OrbitSurface.projection H p ∈ groupRootDepthCore H τ →
        ∀ F : AmbientBall G (OrbitSurface.projection G o) r ≃ᵢ
          AmbientBall H (OrbitSurface.projection H p) r,
          (∀ hr₀ : 0 ≤ r, F (ambientBallRoot G (OrbitSurface.projection G o) r hr₀) =
            ambientBallRoot H (OrbitSurface.projection H p) r hr₀) →
          (WP.V5.Local.ambientBallArea G (OrbitSurface.projection G o) r).map F = WP.V5.Local.ambientBallArea H (OrbitSurface.projection H p) r →
          RootedMeasuredIsometry
            (closedBallSpace (groupPointed G (oldPoint G (OrbitSurface.projection G o))).toPointedMeasured R)
            (closedBallSpace (groupPointed H (oldPoint H (OrbitSurface.projection H p))).toPointedMeasured R) := by
  obtain ⟨D₀,C₁,hD₀,hC₁,hCover⟩ := group_filled_buffer_inside_shallow_old_window
  let W := τ + C₁*((R:ℝ)+D₀+1)
  have hPos : 0 < W := by dsimp only [W]; positivity
  let η := max (τ+W) (Real.log (uniformHeight normInnerCut) - Real.log (uniformHeight fillCut))
  have hη : 0 ≤ η := (add_nonneg hτ hPos.le).trans (le_max_left _ _)
  let b := 2*W + τ + η + capCircumference * Real.exp η
  let r₀ := max (W+1) (b+1)
  have hr₀Pos : 0 < r₀ := (by linarith : 0 < W+1).trans_le (le_max_left _ _)
  refine ⟨r₀,hr₀Pos,?_⟩
  intro G H gD gF hD hF
  let : DiscreteTopology G := gD
  let : IsCancelSMul G ℍ := gF
  let : DiscreteTopology H := hD
  let : IsCancelSMul H ℍ := hF
  intro o p r hr ho hp F hF hOld
  let : MeasurableSpace (FilledPoint G) := borel _
  let : MeasurableSpace (FilledPoint H) := borel _
  have hrPos := hr₀Pos.trans_le hr
  have hW₁ : W+1 ≤ r := (le_max_left _ _).trans hr
  have hSeam : b < r := (lt_add_of_pos_right _ zero_lt_one).trans_le ((le_max_right _ _).trans hr)
  have hDeck : W + normInnerCut < r := by linarith [normInnerCut_le_outer]
  obtain ⟨e,hRoot,hInC,hInD,hFC,hFD,hA⟩ := group_observed_old_window_glues_filling G H hrPos hPos
    (by linarith : W+1/4 ≤ r) F (hF hrPos.le) hOld ho hp hη (le_max_left _ _) (le_max_right _ _) hDeck hSeam
  let x := oldPoint G (OrbitSurface.projection G o)
  let y := oldPoint H (OrbitSurface.projection H p)
  have hBufC := (hCover G (OrbitSurface.projection G o) τ R hτ R.coe_nonneg ho).trans hInC
  have hBufD := (hCover H (OrbitSurface.projection H p) τ R hτ R.coe_nonneg hp).trans hInD
  exact group_filled_atlas_closedBall_measured_isometry_of_buffers G H x y e hRoot hFC hFD R
    (show (0:ℝ) < 1 from zero_lt_one) hBufC hBufD hA

end WP.V5.Spectral.ActualFilledNormal
