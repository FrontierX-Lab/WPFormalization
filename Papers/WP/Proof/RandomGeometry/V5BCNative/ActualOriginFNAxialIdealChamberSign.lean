import Papers.WP.Proof.Local.GenuineCutModuli.OriginalWallFrameSign
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNPhysicalTileCrossings

/-! A cusp's actual cut-chamber side in a genuine lifted cuff frame
is the strict sign of its finite real pole, up to the fixed affine sign
of that cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel.FiniteCut (boundaryAffine_pos_iff boundaryAffine_neg_iff)

private theorem actual_origin_boundary_axis_affine_ideal (Q : SL(2, ℝ)) (x : ℝ) :
    let G := Matrix.SpecialLinearGroup.mapGL ℝ Q
    let H := Matrix.SpecialLinearGroup.mapGL ℝ Q⁻¹
    let v := kleinAction G (finiteKleinIdeal x)
    boundaryAxisAffine Q v = kleinActionDenom H v * (2*x/(1+x^2)) := by
  intro G H v
  have hn : ‖v‖ ≤ 1 := by
    have h := kleinAction_maps_closedDisk G (show finiteKleinIdeal x ∈ closedBall 0 1 by
      simp only [mem_closedBall,dist_zero_right,finiteKleinIdeal_norm,le_refl])
    simpa only [mem_closedBall,dist_zero_right] using h
  have hDen := kleinActionDenom_pos_closed H v hn
  have hInv : kleinAction H v = finiteKleinIdeal x := by
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q⁻¹)
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal x)) = _
    rw [map_inv]
    exact kleinAction_inv_closedDisk G (by simp [finiteKleinIdeal_norm])
  have hRe := congrArg Complex.re hInv
  change (kleinAction H v).re = 2*x/(1+x^2) at hRe
  rw [kleinAction,fractionalAffine,Complex.smul_re,smul_eq_mul,←boundaryAxisAffine_numerator] at hRe
  have h := congrArg (fun y : ℝ => kleinActionDenom H v*y) hRe
  simpa only [mul_inv_cancel_left₀ hDen.ne'] using h

/-- The exact finite pole of a genuine ideal cusp belongs to the same
strict physical side as its original cut chamber. The optional sign
is one fixed coordinate sign for the whole original lifted wall. -/
theorem actual_origin_fn_axial_wall_sign_at_ideal_cusp
    (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ) (hCut : IsSimpleCut Γ cut)
    (L : LiftedWall Γ cut) (Q : SL(2, ℝ)) (hQ : L.val = range (conjugateAxis Q)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ (c : Vertex Γ cut) (x : ℝ), x ≠ 0 →
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal x) ∈
        closure (klein '' CutTree.componentRegion Γ cut c) →
      (positiveChamber Γ cut L c ↔ 0 < s*x) := by
  obtain ⟨s,hs,hFrame⟩ := exists_wallValue_frame_sign Γ cut hCut L Q hQ
  have hz (z : ℍ) : 0 < wallValue Γ cut L z ↔ 0 < s*boundaryAxisAffine Q (klein z) := by
    rw [hFrame]
    rcases hs with rfl | rfl
    · simp only [one_mul]
      exact (boundaryAffine_pos_iff Q z).symm
    · simp only [neg_one_mul,neg_pos]
      exact (boundaryAffine_neg_iff Q z).symm
  refine ⟨s,hs,fun c x hx hX => ?_⟩
  let G := Matrix.SpecialLinearGroup.mapGL ℝ Q
  let H := Matrix.SpecialLinearGroup.mapGL ℝ Q⁻¹
  let v := kleinAction G (finiteKleinIdeal x)
  have hV : ‖v‖ ≤ 1 := by
    have h := kleinAction_maps_closedDisk G (show finiteKleinIdeal x ∈ closedBall 0 1 by
      simp only [mem_closedBall,dist_zero_right,finiteKleinIdeal_norm,le_refl])
    simpa only [mem_closedBall,dist_zero_right] using h
  have hPos : 0 < kleinActionDenom H v*(2/(1+x^2)) :=
    mul_pos (kleinActionDenom_pos_closed _ _ hV) (by positivity)
  have hB : s*boundaryAxisAffine Q v = (kleinActionDenom H v*(2/(1+x^2)))*(s*x) := by
    rw [actual_origin_boundary_axis_affine_ideal]
    ring
  have hS : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hN : s*boundaryAxisAffine Q v ≠ 0 := by
    rw [hB]
    exact mul_ne_zero hPos.ne' (mul_ne_zero hS hx)
  rw [←mul_pos_iff_of_pos_left hPos,←hB]
  by_cases h : positiveChamber Γ cut L c
  · apply iff_of_true h
    obtain ⟨p,hp,hp₀⟩ := h
    have hAll : klein '' CutTree.componentRegion Γ cut c ⊆
        {y | 0 ≤ s*boundaryAxisAffine Q y} := by
      rintro _ ⟨z,hz',rfl⟩
      exact ((hz z).mp ((same_wall_sign_of_component Γ cut L c hp hz').mp hp₀)).le
    exact lt_of_le_of_ne (closure_minimal hAll
      (isClosed_le continuous_const (continuous_const.mul (boundaryAxisAffine Q).continuous)) hX)
      (Ne.symm hN)
  · apply iff_of_false h
    have hAll : klein '' CutTree.componentRegion Γ cut c ⊆
        {y | s*boundaryAxisAffine Q y ≤ 0} := by
      rintro _ ⟨z,hz',rfl⟩
      exact le_of_not_gt ((hz z).not.mp (fun hPos => h ⟨z,hz',hPos⟩))
    exact not_lt_of_ge (closure_minimal hAll
      (isClosed_le (continuous_const.mul (boundaryAxisAffine Q).continuous) continuous_const) hX)

end WP.V5.Brownian.BC
