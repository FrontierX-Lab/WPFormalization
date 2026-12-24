import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCotangentRescaling
import Papers.WP.Proof.Geometry.FubiniStudyMetric

/-! An actual Hermitian metric on the marked cotangent frame over the
punctured Weierstrass coefficients, with its true rescaling weight. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open WP.Geometry.FubiniStudy

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

/-- Squared norm of the original conormal generator. The coefficient
norms have equal total weight under the fourth and sixth scalings. -/
def weierstrassCotangentFrameWeight (A B : ℂ) : ℝ :=
  (‖A‖ ^ 6 + ‖B‖ ^ 4) ^ (-(1 / 12) : ℝ)

theorem weierstrassCotangentFrameWeight_pos {A B : ℂ} (h : A ≠ 0 ∨ B ≠ 0) :
    0 < weierstrassCotangentFrameWeight A B := by
  apply Real.rpow_pos_of_pos
  rcases h with hA | hB
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hA) _) (pow_nonneg (norm_nonneg B) _)
  · exact add_pos_of_nonneg_of_pos (pow_nonneg (norm_nonneg A) _) (pow_pos (norm_pos_iff.mpr hB) _)

private theorem weierstrassWeightedNorm (A B : ℂ) (u : ℂˣ) :
    ‖(u : ℂ) ^ 4 * A‖ ^ 6 + ‖(u : ℂ) ^ 6 * B‖ ^ 4 =
      ‖(u : ℂ)‖ ^ 24 * (‖A‖ ^ 6 + ‖B‖ ^ 4) := by
  simp only [norm_mul, norm_pow]
  ring

/-- The chart metric transforms by the squared norm of the same genuine
cotangent pullback. This records the metric on the original marked line. -/
theorem weierstrassCotangentFrameWeight_rescale (A B : ℂ) (u : ℂˣ) :
    let A' := (u : ℂ) ^ 4 * A
    let B' := (u : ℂ) ^ 6 * B
    weierstrassCotangentFrameWeight A' B' =
      ‖markedCotangentLineEquiv ℂ A B (markedCotangentPullback ℂ A B u
        (markedCotangentParameter ℂ A' B'))‖ ^ 2 * weierstrassCotangentFrameWeight A B := by
  dsimp only
  rw [markedCotangentPullback_parameter,
    weierstrassCotangentFrameWeight, weierstrassWeightedNorm,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (norm_nonneg (u : ℂ)) 24,
    Units.val_inv_eq_inv_val, norm_inv]
  have h : ((24 : ℕ) : ℝ) * (-(1 / 12)) = -(2 : ℝ) := by norm_num
  rw [h, Real.rpow_neg (norm_nonneg (u : ℂ)), Real.rpow_two, inv_pow]
  rfl

/-- The normalized chart with A=1 uses the positive twelfth root of the
actual Fubini–Study metric along the square map. -/
theorem weierstrassCotangentFrameWeight_fourthChart (b : ℂ) :
    weierstrassCotangentFrameWeight 1 b = frameWeight (b ^ 2) ^ (1 / 12 : ℝ) := by
  rw [weierstrassCotangentFrameWeight, norm_one, one_pow, frameWeight, denominator,
    norm_pow, ← pow_mul, ← Real.rpow_neg_eq_inv_rpow]

/-- The normalized chart with B=1 uses the same metric along the cube map. -/
theorem weierstrassCotangentFrameWeight_sixthChart (a : ℂ) :
    weierstrassCotangentFrameWeight a 1 = frameWeight (a ^ 3) ^ (1 / 12 : ℝ) := by
  rw [weierstrassCotangentFrameWeight, norm_one, one_pow, frameWeight, denominator,
    norm_pow, ← pow_mul, ← Real.rpow_neg_eq_inv_rpow, add_comm 1 _]

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
