import Papers.WP.Proof.Geometry.ActualFilledNormal.OldDeepCapOverlap
import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.CrossWeight

/-! The overlap of a literal old observation and an entire selected
stock cap is matched on both its deep part and its outer annulus. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspDisk
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Task2.CriticalMoving

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance wholeFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance wholeFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance wholeSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance wholeSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- Every old point in a retained stock chart is read at a true physical
height. For a shallow root the logarithmic departure from the seam is
bounded by the retained old radius and the fixed outer stock height. -/
theorem old_stock_point_in_observed_height_band (o : ℍ) {τ W η : ℝ}
    (hShallow : OrbitSurface.projection C.lift.group o ∈ rootDepthCore C τ)
    (hDeepWidth : τ + W ≤ η)
    (hOuterWidth : Real.log (uniformHeight normInnerCut) - Real.log (uniformHeight fillCut) ≤ η)
    (j : Fin C.atlas.count) (q : OrbitSurface C.lift.group)
    (hq : q ∈ ball (OrbitSurface.projection C.lift.group o) W)
    (hStock : oldPoint C.lift.group q ∈ (centerFilledChart C.lift.group (sourceCuspEquiv C j)).source) :
    ∃ (y : {y : ℝ // 0 < y}) (θ : ℝ),
      heightPoint C j θ y = q ∧ uniformHeight fillCut < y.val ∧
        |Real.log y.val - Real.log (uniformHeight normInnerCut)| ≤ η := by
  rw [← OrbitSurface.image_ball_projection] at hq
  obtain ⟨z,hz,rfl⟩ := hq
  obtain ⟨g,hg⟩ := actual_frame_of_center_source C j z hStock
  let P := (g : SL(2,ℝ)) * C.atlas.scaling j
  let y : {y : ℝ // 0 < y} := ⟨(P⁻¹ • z).im,(P⁻¹ • z).im_pos⟩
  obtain ⟨θ,hθ⟩ := old_point_of_deck_frame_at_height C j g z y rfl
  refine ⟨y,θ,(oldPoint_isOpenEmbedding C.lift.group).injective hθ,hg,?_⟩
  have hRoot := old_root_height_in_label_frame C o τ hShallow j g
  change (P⁻¹ • o).im ≤ uniformHeight normInnerCut * Real.exp τ at hRoot
  have hLog := Real.log_le_log (P⁻¹ • o).im_pos hRoot
  rw [Real.log_mul (uniform_height_pos normInnerCut normInnerCut_pos).ne' (Real.exp_pos τ).ne',Real.log_exp] at hLog
  have hMoved : dist (Real.log y.val) (Real.log (P⁻¹ • o).im) ≤ W :=
    (UpperHalfPlane.dist_log_im_le (P⁻¹ • z) (P⁻¹ • o)).trans
      (by simpa only [(isometry_smul ℍ P⁻¹).dist_eq] using (mem_ball.mp hz).le)
  rw [Real.dist_eq] at hMoved
  have hUpper := (abs_le.mp hMoved).2
  have hLower : Real.log (uniformHeight fillCut) ≤ Real.log y.val :=
    (Real.log_lt_log (uniform_height_pos fillCut fillCut_pos) hg).le
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem original_height_point_mem_closed_tail (j : Fin C.atlas.count) (θ : ℝ)
    (y : {y : ℝ // 0 < y}) (hy : uniformHeight normInnerCut ≤ y.val) :
    heightPoint C j θ y ∈ closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j)) := by
  let P := C.atlas.scaling j
  let a := C.atlas.generator j
  let z := P • Cusps.upperPoint θ y
  have hZ : (P⁻¹ • z).im = y.val := by
    dsimp only [z]
    rw [inv_smul_smul]
    change ((θ:ℂ)+(y.val:ℂ)*Complex.I).im = y.val
    simp
  change OrbitSurface.projection C.lift.group z ∈
    closure (OrbitSurface.projection C.lift.group '' displacementRegion a normInnerCut)
  rw [closure_cuspRegion C.lift.group a P 1 (generator_signed_frame C j) one_ne_zero normInnerCut normInnerCut_pos]
  refine ⟨z,?_,rfl⟩
  change dist z ((a : SL(2,ℝ)) • z) ≤ 2*normInnerCut
  apply (parabolic_closed_displacement_coordinate_height P a 1 (generator_signed_frame C j) one_ne_zero
    normInnerCut normInnerCut_pos z).mpr
  change Real.log (|(1:ℝ)|/(2 * Real.sinh normInnerCut)) ≤ Real.log (P⁻¹ • z).im
  rw [abs_one,← uniformHeight,hZ]
  exact Real.log_le_log actualCapSeamHeight.property hy

/-- The matching actual old map and the whole true stock cap agree wherever
both are defined. The original old observation must see a collar wide
enough to include the fixed outer stock radius. -/
theorem observed_stock_map_agrees_on_whole_old_overlap {o p : ℍ} {r W τ η : ℝ}
    (hr : 0 < r) (hPos : 0 < W)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hF : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr.le) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr.le)
    (hShallow : OrbitSurface.projection C.lift.group o ∈ rootDepthCore C τ)
    (hη : 0 ≤ η) (hStockWidth : Real.log (uniformHeight normInnerCut) - Real.log (uniformHeight fillCut) ≤ η)
    (hDeckBudget : W + normInnerCut < r)
    (hSeamBudget : 2*W + τ + η + capCircumference * Real.exp η < r)
    (j : Fin C.atlas.count) (k : Fin D.atlas.count) (L : ℂ ≃ₗᵢ[ℝ] ℂ)
    (hImage : observedCapSeamImage C D F j = filledHeightCircle D k actualCapSeamHeight)
    (hBand : ∀ (y θ : ℝ) (_hy : uniformHeight fillCut < y),
      |Real.log y - Real.log (uniformHeight normInnerCut)| ≤ η → ∀ hpos : 0 < y,
      let a := heightPoint C j θ ⟨y,hpos⟩
      ∃ x : ball o r, OrbitSurface.projection C.lift.group x.val = a ∧
        actualStockCuspMap C D j k L (oldPoint C.lift.group a) =
          oldPoint D.lift.group (quotientBallRead C.lift.group D.lift.group F x)) :
    let e := actualOldOpenWindowMap C D hr.le hPos (by linarith [normInnerCut_pos] : W ≤ r) F hF
    let f := actualStockCuspMap C D j k L
    EqOn f e (f.source ∩ e.source) := by
  intro e f x hx
  have hxOld := hx.2
  change x ∈ (actualOldOpenWindowMap C D hr.le hPos (by linarith [normInnerCut_pos] : W ≤ r) F hF).source at hxOld
  rw [actualOldOpenWindowMap_source] at hxOld
  obtain ⟨q,hq,rfl⟩ := hxOld
  by_cases hDeep : q ∈ closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))
  · exact observed_stock_map_agrees_on_closed_tail C D hr hPos F hF hShallow hη hDeckBudget hSeamBudget j k L
      hImage (fun θ => hBand actualCapSeamHeight.val θ actualCapSeamHeight_in_stock
        (by simpa [actualCapSeamHeight] using hη) actualCapSeamHeight.property) q hq hDeep
  · obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective C.lift.group q
    have hxStock := hx.1
    change oldPoint C.lift.group (OrbitSurface.projection C.lift.group z) ∈
      (actualStockCuspMap C D j k L).source at hxStock
    rw [actualStockCuspMap_source] at hxStock
    obtain ⟨g,hg⟩ := actual_frame_of_center_source C j z hxStock
    let P := (g : SL(2,ℝ)) * C.atlas.scaling j
    let y : {y : ℝ // 0 < y} := ⟨(P⁻¹ • z).im,(P⁻¹ • z).im_pos⟩
    obtain ⟨θ,hθ⟩ := old_point_of_deck_frame_at_height C j g z y rfl
    have hq' : heightPoint C j θ y = OrbitSurface.projection C.lift.group z :=
      (oldPoint_isOpenEmbedding C.lift.group).injective hθ
    have hyLt : y.val < uniformHeight normInnerCut := by
      apply lt_of_not_ge
      intro hy
      exact hDeep (hq' ▸ original_height_point_mem_closed_tail C j θ y hy)
    have hyRange : |Real.log y.val - Real.log (uniformHeight normInnerCut)| ≤ η := by
      have hd := (Real.log_lt_log y.property hyLt).le
      have hu := (Real.log_lt_log (uniform_height_pos _ fillCut_pos) hg).le
      rw [abs_of_nonpos (sub_nonpos.mpr hd)]
      linarith
    obtain ⟨w,hw,hMap⟩ := hBand y.val θ hg hyRange y.property
    have hBall : (upstairsBallProjection C.lift.group w).val ∈ ball (OrbitSurface.projection C.lift.group o) W := by
      change OrbitSurface.projection C.lift.group w.val ∈ _
      rwa [hw,hq']
    have he := actualOldOpenWindowMap_apply_point C D hr.le hPos (by linarith [normInnerCut_pos] : W ≤ r)
      F hF (upstairsBallProjection C.lift.group w) hBall
    change e (oldPoint C.lift.group (OrbitSurface.projection C.lift.group w.val)) = _ at he
    rw [hw,hq'] at he
    rw [hq'] at hMap
    exact hMap.trans he.symm

end WP.V5.Spectral.ActualFilledNormal
