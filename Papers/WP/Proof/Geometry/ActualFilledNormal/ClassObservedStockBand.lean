import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassShallowRoot
import Papers.WP.Proof.Geometry.ActualFilledNormal.StockHeightCircles
import Papers.WP.Proof.Geometry.ActualCuspDisk.OldWindowHalo

/-! The exact original large old observation determines the same normalized
stock-disk map on the entire shared band of a visible cap. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspRelative
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.CuspDisk WP.V5.Task2.CriticalMoving

variable (Γ Δ : Subgroup SL(2,ℝ))
  [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- One physical isometry of the enlarged old observation gives a single
stock map on every angular point from each visible original cap's band. -/
theorem old_rooted_ball_recovers_class_stock_band
    {o p : ℍ} {r W τ η : ℝ} (hr : 0 < r)
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (hF : F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
      ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le)
    (ho : OrbitSurface.projection Γ o ∈ groupRootDepthCore Γ τ)
    (hDeckBudget : W+normInnerCut < r)
    (hSeamBudget : 2*W+τ+η+capCircumference*Real.exp η < r)
    (z : ℍ) (hz : dist z o ≤ W) (c : ParabolicCuspClass Γ)
    (hc : OrbitSurface.projection Γ z ∈ closure (cuspClassRegionAt Γ normInnerCut c)) :
    ∃ (d : ParabolicCuspClass Δ) (L : ℂ ≃ₗᵢ[ℝ] ℂ),
      let f := classStockCuspMap Γ Δ c d L
      (∀ y : {y : ℝ // 0 < y}, uniformHeight fillCut < y.val →
        f '' groupFilledHeightCircle Γ c y = groupFilledHeightCircle Δ d y) ∧
      (∃ x : ball o r, x.val = z ∧
        quotientBallRead Γ Δ F x ∈ closure (cuspClassRegionAt Δ normInnerCut d) ∧
        f (oldPoint Γ (OrbitSurface.projection Γ z)) =
          oldPoint Δ (quotientBallRead Γ Δ F x)) ∧
      ∀ (y θ : ℝ) (_hy : uniformHeight fillCut < y),
        |Real.log y - Real.log (uniformHeight normInnerCut)| ≤ η →
        ∀ hpos : 0 < y,
        let a := OrbitSurface.projection Γ (classUnitFrame Γ c • Cusps.upperPoint θ ⟨y,hpos⟩)
        ∃ x : ball o r,
          OrbitSurface.projection Γ x.val = a ∧
          f (oldPoint Γ a) = oldPoint Δ (quotientBallRead Γ Δ F x) := by
  obtain ⟨E,hE,hRead,hFwd,hBwd⟩ := pointed_ball_recognizes_short_decks_with_lift Γ Δ hr F hF
  have hBwd' (b : Δ) (hb : dist (b • E o) (E o) < 2*r) :
      ∃ a : Γ, ∀ x : ℍ, E (a • x) = b • E x := hBwd b (by simpa only [hE] using hb)
  have hDeck : 2*dist z o + 2*normInnerCut < 2*r := by linarith
  obtain ⟨a,b,ha,hAct,hDisp,hTarget⟩ := old_window_visible_cuspClass_transport Γ Δ E o (2*r)
    hFwd hBwd' z normInnerCut normInnerCut_pos hDeck c hc
  let d := Quotient.mk (parabolicCuspSetoid Δ) b
  obtain ⟨g,h,L,hHeight,hPhysical,hStock,_⟩ :=
    class_stock_cusp_map_of_matched_primitive Γ Δ E c d a b ha rfl hAct
  let P := (g : SL(2,ℝ)) * classUnitFrame Γ c
  have hUp : uniformHeight normInnerCut ≤ (P⁻¹ • z).im := by
    rw [hPhysical z] at hDisp
    have hS : 1 / (2*(P⁻¹ • z).im) ≤ Real.sinh normInnerCut := by
      apply Real.arsinh_le_arsinh.mp
      rw [Real.arsinh_sinh]
      linarith
    rw [uniformHeight,div_le_iff₀ (by positivity [Real.sinh_pos_iff.mpr normInnerCut_pos])]
    have hMul := (div_le_iff₀ (show 0 < 2*(P⁻¹ • z).im by positivity [(P⁻¹ • z).im_pos])).mp hS
    nlinarith only [hMul]
  have hStockHeight : uniformHeight fillCut < uniformHeight normInnerCut := by
    unfold uniformHeight
    apply one_div_lt_one_div_of_lt
    · positivity [Real.sinh_pos_iff.mpr normInnerCut_pos]
    · exact mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr
        WP.V5.Spectral.PlanarCutoffs.normInnerCut_lt_fillCut) (by norm_num)
  have hz' : z ∈ ball o r := mem_ball.mpr (by linarith [normInnerCut_pos])
  let x₀ : ball o r := ⟨z,hz'⟩
  have hAt : quotientBallRead Γ Δ F x₀ ∈ closure (cuspClassRegionAt Δ normInnerCut d) := by
    rw [← hRead x₀]
    exact hTarget
  have hAtStock := (hStock z (hStockHeight.trans_le hUp)).trans
    (congrArg (oldPoint Δ) (hRead x₀))
  have hLevels := class_stock_map_image_height_circle Γ Δ E c d g h L hHeight hStock
  refine ⟨d,L,hLevels,⟨x₀,rfl,hAt,hAtStock⟩,fun y θ hy hyBand hpos => ?_⟩
  obtain ⟨x,hX,hY,hDist⟩ := old_window_has_lift_of_normalized_cap_band Γ
    (classUnitFrame Γ c) g o z (group_unit_frame_root_height_le Γ c g o τ ho)
    hz hUp y θ hpos (classUnitFrame_periodic Γ c ⟨y,hpos⟩) hyBand
  let x' : ball o r := ⟨x,mem_ball.mpr (hDist.trans_lt hSeamBudget)⟩
  have hSource : uniformHeight fillCut < (P⁻¹ • x).im := by
    change (P⁻¹ • x).im = y at hY
    rwa [hY]
  refine ⟨x',hX,?_⟩
  rw [← hX,hStock x hSource,hRead x']

end WP.V5.Spectral.ActualFilledNormal
