import Papers.WP.Proof.Geometry.ActualFilledNormal.StockHeightCircles
import Papers.WP.Proof.Geometry.ActualFilledNormal.OldWindowCusps
import Papers.WP.Proof.Geometry.ActualCuspDisk.OldWindowHalo

/-! A visible labelled original cap has its complete physical seam band
transported by the same map as the original observed old ball. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspRelative
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.CuspDisk WP.V5.Task2.CriticalMoving

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance seamFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance seamFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance seamSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance seamSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- On every angular point of the original seam band, the actual cap chart
map agrees with the supplied old ambient-ball map. The selected lift
preserves the given physical height, not just the quotient distance. -/
theorem old_rooted_ball_recovers_cap_seam_and_levels {o p : ℍ} {r W τ η : ℝ} (hr : 0 < r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hF : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr.le) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr.le)
    (ho : OrbitSurface.projection C.lift.group o ∈ rootDepthCore C τ)
    (hDeckBudget : W + normInnerCut < r)
    (hSeamBudget : 2*W + τ + η + capCircumference * Real.exp η < r)
    (z : ℍ) (hz : dist z o ≤ W) (j : Fin C.atlas.count)
    (hj : OrbitSurface.projection C.lift.group z ∈
      closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))) :
    ∃ (k : Fin D.atlas.count) (L : ℂ ≃ₗᵢ[ℝ] ℂ),
      (∀ y : {y : ℝ // 0 < y}, uniformHeight fillCut < y.val →
        actualStockCuspMap C D j k L '' filledHeightCircle C j y = filledHeightCircle D k y) ∧
      (∃ x : ball o r, x.val = z ∧ quotientBallRead C.lift.group D.lift.group F x ∈
        closure (cuspRegion D.lift.group normInnerCut (D.atlas.generator k)) ∧
        actualStockCuspMap C D j k L (oldPoint C.lift.group (OrbitSurface.projection C.lift.group z)) =
          oldPoint D.lift.group (quotientBallRead C.lift.group D.lift.group F x)) ∧
      ∀ (y θ : ℝ) (_hy : uniformHeight fillCut < y),
        |Real.log y - Real.log (uniformHeight normInnerCut)| ≤ η →
        ∀ hpos : 0 < y,
        let a := OrbitSurface.projection C.lift.group (C.atlas.scaling j • Cusps.upperPoint θ ⟨y,hpos⟩)
        ∃ x : ball o r,
          OrbitSurface.projection C.lift.group x.val = a ∧
          actualStockCuspMap C D j k L (oldPoint C.lift.group a) =
            oldPoint D.lift.group (quotientBallRead C.lift.group D.lift.group F x) := by
  obtain ⟨E,hE,hRead,hFwd,hBwd⟩ :=
    pointed_ball_recognizes_short_decks_with_lift C.lift.group D.lift.group hr F hF
  have hBwd' (b : D.lift.group) (hb : dist (b • E o) (E o) < 2*r) :
      ∃ a : C.lift.group, ∀ x : ℍ, E (a • x) = b • E x := hBwd b (by simpa only [hE] using hb)
  have hDeck : 2 * dist z o + 2*normInnerCut < 2*r := by linarith
  obtain ⟨k,a,b,ha,hb,hAB,hD,hAnchor⟩ := old_window_visible_cusp_transport C D E o (2*r)
    hFwd hBwd' z normInnerCut normInnerCut_pos hDeck j hj
  obtain ⟨g,h,L,hHeight,hDisp,hStock,_⟩ := actual_stock_cusp_map_of_matched_primitive C D E j k a b ha hb hAB
  let P := (g : SL(2,ℝ)) * C.atlas.scaling j
  have hUp : uniformHeight normInnerCut ≤ (P⁻¹ • z).im := by
    rw [hDisp z] at hD
    have hS : 1 / (2*(P⁻¹ • z).im) ≤ Real.sinh normInnerCut := by
      apply Real.arsinh_le_arsinh.mp
      rw [Real.arsinh_sinh]
      linarith
    rw [uniformHeight,div_le_iff₀ (by positivity [Real.sinh_pos_iff.mpr normInnerCut_pos])]
    have hMul := (div_le_iff₀ (show 0 < 2*(P⁻¹ • z).im by positivity [(P⁻¹ • z).im_pos])).mp hS
    nlinarith only [hMul]
  have hLevel := actual_stock_map_image_height_circle C D E j k g h L hHeight hStock
  have hz' : z ∈ ball o r := mem_ball.mpr (by linarith [normInnerCut_pos])
  have hAt : quotientBallRead C.lift.group D.lift.group F (⟨z,hz'⟩ : ball o r) ∈
      closure (cuspRegion D.lift.group normInnerCut (D.atlas.generator k)) := by
    rw [← hRead ⟨z,hz'⟩]
    exact hAnchor
  have hStockHeight : uniformHeight fillCut < uniformHeight normInnerCut := by
    unfold uniformHeight
    apply one_div_lt_one_div_of_lt
    · positivity [Real.sinh_pos_iff.mpr normInnerCut_pos]
    · exact mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr
        WP.V5.Spectral.PlanarCutoffs.normInnerCut_lt_fillCut) (by norm_num)
  have hAtStock := (hStock z (hStockHeight.trans_le hUp)).trans
    (congrArg (oldPoint D.lift.group) (hRead ⟨z,hz'⟩))
  refine ⟨k,L,hLevel,⟨⟨z,hz'⟩,rfl,hAt,hAtStock⟩,fun y θ hy hyBand hpos => ?_⟩
  obtain ⟨x,hX,hY,hDist⟩ := old_window_has_lift_of_cap_seam_band C o z ho hz j g hUp y θ hpos hyBand
  let x' : ball o r := ⟨x,mem_ball.mpr (hDist.trans_lt hSeamBudget)⟩
  have hSource : uniformHeight fillCut < (P⁻¹ • x).im := by
    change (P⁻¹ • x).im = y at hY
    rwa [hY]
  refine ⟨x',hX,?_⟩
  rw [← hX,hStock x hSource, hRead x']

/-- The exact same cap map agrees with the observed old map on the entire
visible seam band. -/
theorem old_rooted_ball_recovers_cap_seam_map {o p : ℍ} {r W τ η : ℝ} (hr : 0 < r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hF : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr.le) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr.le)
    (ho : OrbitSurface.projection C.lift.group o ∈ rootDepthCore C τ)
    (hDeckBudget : W + normInnerCut < r)
    (hSeamBudget : 2*W + τ + η + capCircumference * Real.exp η < r)
    (z : ℍ) (hz : dist z o ≤ W) (j : Fin C.atlas.count)
    (hj : OrbitSurface.projection C.lift.group z ∈
      closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))) :
    ∃ (k : Fin D.atlas.count) (L : ℂ ≃ₗᵢ[ℝ] ℂ),
      ∀ (y θ : ℝ) (_hy : uniformHeight fillCut < y),
        |Real.log y - Real.log (uniformHeight normInnerCut)| ≤ η →
        ∀ hpos : 0 < y,
        let a := OrbitSurface.projection C.lift.group (C.atlas.scaling j • Cusps.upperPoint θ ⟨y,hpos⟩)
        ∃ x : ball o r,
          OrbitSurface.projection C.lift.group x.val = a ∧
          actualStockCuspMap C D j k L (oldPoint C.lift.group a) =
            oldPoint D.lift.group (quotientBallRead C.lift.group D.lift.group F x) := by
  obtain ⟨k,L,_,_,hBand⟩ := old_rooted_ball_recovers_cap_seam_and_levels C D hr F hF
    ho hDeckBudget hSeamBudget z hz j hj
  exact ⟨k,L,hBand⟩

end WP.V5.Spectral.ActualFilledNormal
