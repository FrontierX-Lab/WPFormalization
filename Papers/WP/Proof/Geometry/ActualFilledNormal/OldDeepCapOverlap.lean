import Papers.WP.Proof.Geometry.ActualFilledNormal.CapSeamUniqueness
import Papers.WP.Proof.Geometry.ActualFilledNormal.OldOpenWindowMap

/-! A second observation of one true cap at an arbitrary point of its old
closed tail inherits the same label and rotation determined by its seam. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspRelative WP.V5.Task2.CriticalMoving

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance deepFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance deepFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance deepSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance deepSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- The exact stock map chosen from the whole original seam also agrees
with the observed old map at every retained deep point in the same cap. -/
theorem observed_stock_map_agrees_on_closed_tail {o p : ℍ} {r W τ η : ℝ} (hr : 0 < r) (hPos : 0 < W)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hF : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr.le) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr.le)
    (hShallow : OrbitSurface.projection C.lift.group o ∈ rootDepthCore C τ)
    (hη : 0 ≤ η) (hDeckBudget : W + normInnerCut < r)
    (hSeamBudget : 2*W + τ + η + capCircumference * Real.exp η < r)
    (j : Fin C.atlas.count) (k : Fin D.atlas.count) (L : ℂ ≃ₗᵢ[ℝ] ℂ)
    (hImage : observedCapSeamImage C D F j = filledHeightCircle D k actualCapSeamHeight)
    (hMatches : ∀ θ : ℝ, ∃ x : ball o r,
      OrbitSurface.projection C.lift.group x.val = heightPoint C j θ actualCapSeamHeight ∧
      actualStockCuspMap C D j k L (oldPoint C.lift.group (heightPoint C j θ actualCapSeamHeight)) =
        oldPoint D.lift.group (quotientBallRead C.lift.group D.lift.group F x))
    (q : OrbitSurface C.lift.group) (hq : q ∈ ball (OrbitSurface.projection C.lift.group o) W)
    (hqTail : q ∈ closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))) :
    actualStockCuspMap C D j k L (oldPoint C.lift.group q) =
      actualOldOpenWindowMap C D hr.le hPos (by linarith [normInnerCut_pos] : W ≤ r) F hF
        (oldPoint C.lift.group q) := by
  rw [← OrbitSurface.image_ball_projection] at hq
  obtain ⟨z,hz,rfl⟩ := hq
  obtain ⟨k',L',hImage',_,⟨x,hx,hAt⟩,hBand⟩ :=
    observed_cap_seam_matches_anchor C D hr F hF hShallow hη hDeckBudget hSeamBudget j z hz hqTail
  have hEq : k'.val = k := by
    by_contra hne
    have hd := filledHeightCircle_disjoint D k'.val k hne actualCapSeamHeight actualCapSeamHeight_in_stock
    rw [← hImage',hImage] at hd
    exact Set.disjoint_left.mp hd (mem_range_self (0:ℝ)) (mem_range_self (0:ℝ))
  have hSeam : EqOn (actualStockCuspMap C D j k L) (actualStockCuspMap C D j k L')
      (filledHeightCircle C j actualCapSeamHeight) := by
    rintro _ ⟨θ,rfl⟩
    obtain ⟨w,hw,hW⟩ := hMatches θ
    obtain ⟨v,hv,hV⟩ := hBand actualCapSeamHeight.val θ actualCapSeamHeight_in_stock
      (by simpa [actualCapSeamHeight] using hη) actualCapSeamHeight.property
    have he : upstairsBallProjection C.lift.group w = upstairsBallProjection C.lift.group v :=
      Subtype.ext (hw.trans hv.symm)
    have hRead : quotientBallRead C.lift.group D.lift.group F w = quotientBallRead C.lift.group D.lift.group F v :=
      congrArg (fun a => (F a).val) he
    rw [hEq] at hV
    exact hW.trans ((congrArg (oldPoint D.lift.group) hRead).trans hV.symm)
  have hL := stock_linear_eq_of_eqOn_actual_seam C D j k L L' hSeam
  rw [hEq,← hL] at hAt
  have hIn : (upstairsBallProjection C.lift.group x).val ∈
      ball (OrbitSurface.projection C.lift.group o) W :=
    (OrbitSurface.dist_projection_le C.lift.group x.val o).trans_lt (hx.symm ▸ (mem_ball.mp hz))
  have hOld := actualOldOpenWindowMap_apply_point C D hr.le hPos
    (by linarith [normInnerCut_pos] : W ≤ r) F hF (upstairsBallProjection C.lift.group x) hIn
  have hOld' : actualOldOpenWindowMap C D hr.le hPos (by linarith [normInnerCut_pos] : W ≤ r) F hF
      (oldPoint C.lift.group (OrbitSurface.projection C.lift.group z)) =
      oldPoint D.lift.group (quotientBallRead C.lift.group D.lift.group F x) := by
    change actualOldOpenWindowMap C D hr.le hPos (by linarith [normInnerCut_pos] : W ≤ r) F hF
      (oldPoint C.lift.group (OrbitSurface.projection C.lift.group x.val)) = _ at hOld
    rwa [hx] at hOld
  exact hAt.trans hOld'.symm

end WP.V5.Spectral.ActualFilledNormal
