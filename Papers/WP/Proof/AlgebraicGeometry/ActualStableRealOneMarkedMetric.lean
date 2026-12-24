import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedPieces
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOneCurvature
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCotangentPowerChern
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCotangentMetric

/-! The two Weierstrass chart metrics have the cotangent transformation law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open ComplexEtale ComplexEtale.Pieces WeierstrassProjective WP.Geometry.FubiniStudy


theorem powerMetric_smooth (m : ℕ) : ContDiff ℝ ∞ (normalizedCotangentPowerFrameMetric m) := by
  have h : ContDiff ℝ ∞ (fun z : ℂ => frameWeight (z ^ m)) :=
    frameWeight_contDiff.comp (contDiff_id.pow m)
  have e : normalizedCotangentPowerFrameMetric m =
      fun z => Real.exp (Real.log (frameWeight (z ^ m)) * (1 / 12)) :=
    funext fun _ => Real.rpow_def_of_pos (frameWeight_pos _) _
  rw [e]
  exact ((h.log (fun _ => (frameWeight_pos _).ne')).mul contDiff_const).exp

theorem powerMetric_pos (m : ℕ) (z : ℂ) : 0 < normalizedCotangentPowerFrameMetric m z :=
  Real.rpow_pos_of_pos (frameWeight_pos _) _

def chartMetric (b : Bool) (x : Model 1) : ℝ :=
  normalizedCotangentPowerFrameMetric (if b then 2 else 3) (x 0)

theorem chartMetric_weight (b : Bool) (x : Model 1) :
    chartMetric b x = weierstrassCotangentFrameWeight
      (if b then 1 else x 0) (if b then x 0 else 1) := by
  cases b
  · exact (weierstrassCotangentFrameWeight_sixthChart (x 0)).symm
  exact (weierstrassCotangentFrameWeight_fourthChart (x 0)).symm

theorem chartMetric_scale {b c : Bool} (x y : Model 1) (u : ℂ) (hu : u ≠ 0)
    (h₁ : u ^ 4 * (if b then 1 else x 0) = (if c then 1 else y 0))
    (h₂ : u ^ 6 * (if b then x 0 else 1) = (if c then y 0 else 1)) :
    chartMetric b x = Complex.normSq u * chartMetric c y := by
  let A := if b then (1 : ℂ) else x 0
  let B := if b then x 0 else (1 : ℂ)
  have h := weierstrassCotangentFrameWeight_rescale A B (Units.mk0 u hu)
  dsimp only at h
  rw [markedCotangentPullback_parameter, Units.val_inv_eq_inv_val] at h
  change weierstrassCotangentFrameWeight (u ^ 4 * A) (u ^ 6 * B) =
    ‖u⁻¹‖ ^ 2 * weierstrassCotangentFrameWeight A B at h
  rw [chartMetric_weight,chartMetric_weight,← h₁,← h₂,h, norm_inv,inv_pow,
    Complex.normSq_eq_norm_sq, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)),
    one_mul]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
