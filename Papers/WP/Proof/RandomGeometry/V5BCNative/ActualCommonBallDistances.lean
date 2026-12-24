import Papers.WP.Proof.RandomGeometry.V5BCNative.SmoothNativeBalls.Sampled
import Papers.WP.Proof.Geometry.ProperMeasuredTruncation.TailBound
import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions

/-! The exponential proper-distance error on the original common-ball event
of Y.3, retaining the ambient distance, area and root. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped NNReal

namespace WP.V5.Brownian.BC.SmoothNativeBalls

open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.ProperTruncation
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements

/-- All the compact costs through the common radius vanish, so the exact
integral local GHP and GP costs are bounded solely by their exponential tail. -/
theorem localGHP_GP_le_exp_of_common_measured_ball (X Y : ProperPointedMeasured) (R : ℝ≥0)
    (h : RootedMeasuredIsometry (closedBallSpace X.toPointedMeasured R)
      (closedBallSpace Y.toPointedMeasured R)) :
    localGHP X Y ≤ Real.exp (-(R:ℝ)) ∧ localGP X Y ≤ Real.exp (-(R:ℝ)) := by
  obtain ⟨e,he,hem⟩ := h
  have hSmall (r : ℝ≥0) (hr : r ≤ R) :
      RootedMeasuredIsometry (closedBallSpace X.toPointedMeasured r)
        (closedBallSpace Y.toPointedMeasured r) := by
    obtain ⟨er,her,hm,_⟩ := larger_ball_restrict_same_isometry X.toPointedMeasured Y.toPointedMeasured r R hr e he hem
    exact ⟨er,her,hm⟩
  let G (r : ℝ≥0) := compactGHP (closedBallSpace X.toPointedMeasured r) (closedBallSpace Y.toPointedMeasured r)
  let P (r : ℝ≥0) := compactGP (closedBallSpace X.toPointedMeasured r) (closedBallSpace Y.toPointedMeasured r)
  have hG (r : ℝ≥0) := Classical.compact_finite_rooted_ghp (X.closedBall r) (Y.closedBall r) (X.closedBall r)
  have hP (r : ℝ≥0) := Classical.compact_finite_rooted_gp (X.closedBall r) (Y.closedBall r) (X.closedBall r)
  have hG0 (r : ℝ≥0) (hr : r ≤ R) : G r = 0 := (hG r).2.2.2.mpr (hSmall r hr)
  have hP0 (r : ℝ≥0) (hr : r ≤ R) : P r = 0 := by
    apply le_antisymm _ (hP r).1
    exact (CompactMeasuredComparison.compactGP_le_compactGHP (X.closedBall r) (Y.closedBall r)).trans
      (hG0 r hr).le
  exact ⟨capped_exp_tail_le G (ProperCosts.ball_ghp_measurable X Y) (fun r => (hG r).1) R hG0,
    capped_exp_tail_le P (ProperCosts.ball_gp_measurable X Y) (fun r => (hP r).1) R hP0⟩

/-- On the very same genuine WP or q-star surface quotient balls in (Y.11),
the full area and original root give this deterministic local distance estimate. -/
theorem native_y3_common_ball_local_distance (C : QuotientClassicalGeometry)
    (Γ Δ : SurfaceGroup) (x : OrbitSurface Γ) (y : OrbitSurface Δ) (R : ℝ≥0)
    (h : NativeSmoothBallRelation C Γ Δ x y R) :
    localGHP (quotientPointedAt C Γ x) (quotientPointedAt C Δ y) ≤ Real.exp (-(R:ℝ)) ∧
    localGP (quotientPointedAt C Γ x) (quotientPointedAt C Δ y) ≤ Real.exp (-(R:ℝ)) := by
  obtain ⟨e,he,hm,_⟩ := h
  exact localGHP_GP_le_exp_of_common_measured_ball _ _ R ⟨e,he,hm⟩

end WP.V5.Brownian.BC.SmoothNativeBalls
