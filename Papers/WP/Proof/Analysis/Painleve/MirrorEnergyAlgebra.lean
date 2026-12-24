import Papers.WP.Proof.Analysis.Painleve.PainleveMirrorAlgebra

noncomputable section
namespace WP.Analysis.PainleveMirror

/-- The actual first regularized velocity computed from finite PI data. -/
def thetaVelocity (t v : ℂ) : ℂ := -v * t ^ 3 / 2

theorem thetaVelocity_eq_field (z t v : ℂ) (ht : t ≠ 0) :
    thetaVelocity t v = thetaField z t (recoverXi z t v) := by
  unfold thetaVelocity thetaField recoverXi
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring

theorem thetaVelocity_energy (z t v : ℂ) (ht : t ≠ 0) :
    thetaVelocity t v ^ 2 - 1 =
      -3 * z * t ^ 4 + (1 / 4 : ℂ) * energy z (t ^ (-2 : ℤ)) v * t ^ 6 := by
  rw [thetaVelocity_eq_field z t v ht, thetaField_energy z t (recoverXi z t v) ht,
    velocity_recoverXi z t v ht]
  ring

theorem recoverXi_scaled_identity (z t v : ℂ) (ht : t ≠ 0) :
    recoverXi z t v * t ^ 6 = 2 * (1 - thetaVelocity t v) - 3 * z * t ^ 4 - 3 * t ^ 5 := by
  unfold recoverXi thetaVelocity
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring

theorem thetaVelocity_neg (t v : ℂ) : thetaVelocity (-t) v = -thetaVelocity t v := by
  unfold thetaVelocity
  ring

theorem invSquare_neg (t : ℂ) : (-t) ^ (-2 : ℤ) = t ^ (-2 : ℤ) := by
  simp only [zpow_neg, zpow_ofNat, neg_sq]

/-- One of the two square-root signs lies near the positive regularized velocity.
This elementary factorization does not assume that the squared error is small. -/
theorem min_distance_to_sign_le_square_error (w : ℂ) :
    ‖w - 1‖ ≤ ‖w ^ 2 - 1‖ ∨ ‖-w - 1‖ ≤ ‖w ^ 2 - 1‖ := by
  have hfactor : ‖w ^ 2 - 1‖ = ‖w - 1‖ * ‖w + 1‖ := by
    rw [show w ^ 2 - 1 = (w - 1) * (w + 1) by ring, norm_mul]
  have htri := norm_sub_le (w + 1) (w - 1)
  rw [show w + 1 - (w - 1) = (2 : ℂ) by ring] at htri
  norm_num only [Complex.norm_ofNat] at htri
  by_cases hplus : 1 ≤ ‖w + 1‖
  · left
    rw [hfactor]
    nlinarith [norm_nonneg (w - 1)]
  · right
    have hminus : 1 ≤ ‖w - 1‖ := by linarith
    rw [show -w - 1 = -(w + 1) by ring, norm_neg, hfactor]
    nlinarith [norm_nonneg (w + 1)]

end WP.Analysis.PainleveMirror
