import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesBoundary

/-! Angular evaluation of the boundary flux for a radial logarithmic cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral Plane
open Physical.Liouville.Puncture

local notation "Ω" => ℂ → ℂ →L[ℝ] ℝ

def angular (z : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (z⁻¹ • (ContinuousLinearMap.id ℝ ℂ))

theorem angular_apply (z v : ℂ) : angular z v = (v / z).im := by
  simp [angular, div_eq_mul_inv, mul_comm]

theorem angular_tangent {z : ℂ} (hz : z ≠ 0) : angular z (Complex.I * z) = 1 := by
  rw [angular_apply, mul_div_cancel_right₀ _ hz, Complex.I_im]

theorem log_derivative {z : ℂ} (hz : z ≠ 0) (u : ℂ) :
    dir u logSquare z = (‖z‖ ^ 2)⁻¹ * (2 * ⟪z, u⟫_ℝ) := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) z).norm_sq.log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  change fderiv ℝ (fun x : ℂ => Real.log (‖id x‖ ^ 2)) z u = _
  rw [h.fderiv]
  simp only [id_eq, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, two_smul, _root_.add_apply, ← two_mul]
  rfl

def shell (a : ℝ) (P : ℝ → ℝ) (z : ℂ) : ℝ :=
  2 / (a * ‖z‖ ^ 2) * P (2 * Real.log ‖z‖ / a)

theorem radial_exterior (a : ℝ) (b : Ω) {z : ℂ} (hz : z ≠ 0) :
    exterior (annulus a) b z = shell a (deriv Physical.Liouville.Puncture.profile) z * b z
      (Complex.I * z) := by
  have h (u : ℂ) : dir u (annulus a) z =
      deriv Physical.Liouville.Puncture.profile (logSquare z / a) * ((‖z‖ ^ 2)⁻¹ * (2 * ⟪z, u⟫_ℝ)
        / a) := by
    rw [← log_derivative hz, ← profile_dir profile_smooth hz]
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L u) ((annulus_near a hz).fderiv_eq)
  have hm : Complex.I * z = ⟪z, (1 : ℂ)⟫_ℝ • Complex.I - ⟪z, Complex.I⟫_ℝ • (1 : ℂ) := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [exterior, h, h, shell, log_square, hm, map_sub, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
