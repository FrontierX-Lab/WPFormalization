import Papers.WP.Proof.Geometry.FubiniStudyCurvature
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The actual normalized curvature pulled back along the power maps on
the two Weierstrass charts, integrated with their isotropy weights. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set WP.Geometry.FubiniStudy
open scoped Topology ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

/-- The real density of one twelfth of the actual Fubini–Study curvature
pulled back by the normalized complex power chart. -/
def normalizedCotangentPowerDensity (m : ℕ) (z : ℂ) : ℝ :=
  (1 / 12) * (Complex.I / (2 * Real.pi) * extDeriv connectionForm (z ^ m)
    ![fderiv ℝ (fun w : ℂ => w ^ m) z 1,
      fderiv ℝ (fun w : ℂ => w ^ m) z Complex.I]).re

private theorem powerDerivative_apply (m : ℕ) (z v : ℂ) :
    fderiv ℝ (fun w : ℂ => w ^ m) z v = ((m : ℂ) * z ^ (m - 1)) * v := by
  rw [((hasDerivAt_pow m z).hasFDerivAt.restrictScalars ℝ).fderiv]
  change v * ((m : ℂ) * z ^ (m - 1)) = _
  exact mul_comm _ _

theorem normalizedCotangentPowerDensity_apply (m : ℕ) (z : ℂ) :
    normalizedCotangentPowerDensity m z =
      ((m : ℝ) ^ 2 / (12 * Real.pi)) * (‖z‖ ^ (2 * m - 2) / (1 + ‖z‖ ^ (2 * m)) ^ 2) := by
  simp only [normalizedCotangentPowerDensity, powerDerivative_apply, mul_one]
  rw [mul_comm ((m : ℂ) * z ^ (m - 1)) Complex.I, normalized_curvature_positive_direction]
  simp only [fsDensity, norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
  rw [← pow_mul, ← pow_mul, show (m - 1) * 2 = 2 * m - 2 by omega,
    Nat.mul_comm m 2]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem radial_integral (d : ℕ) (hd : 0 < d) :
    ∫ x : ℝ in Ioi 0, x ^ (d - 1) / (1 + x ^ d) ^ 2 = (d : ℝ)⁻¹ := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hDeriv (x : ℝ) (hx : x ∈ Ici 0) :
      HasDerivAt (fun t : ℝ => -(1 + t ^ d)⁻¹ / (d : ℝ))
        (x ^ (d - 1) / (1 + x ^ d) ^ 2) x := by
    have hden : 1 + x ^ d ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hx _)).ne'
    have h := (((hasDerivAt_pow d x).const_add 1).inv hden).neg.div_const (d : ℝ)
    convert h using 1
    field_simp [hd', hden]
  have hLim : Tendsto (fun t : ℝ => -(1 + t ^ d)⁻¹ / (d : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => 1 + t ^ d) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_pow_atTop hd.ne')
    simpa using h.inv_tendsto_atTop.neg.div_const (d : ℝ)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) hDeriv
    (fun x hx => div_nonneg (pow_nonneg hx.le _) (sq_nonneg _)) hLim]
  simp [zero_pow hd.ne', div_eq_mul_inv]

/-- Integrate the actual normalized curvature on its affine chart. -/
theorem integral_normalizedCotangentPowerDensity (m : ℕ) (hm : 0 < m) :
    ∫ z : ℂ, normalizedCotangentPowerDensity m z = (m : ℝ) / 12 := by
  simp_rw [normalizedCotangentPowerDensity_apply]
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 *
        (((m : ℝ) ^ 2 / (12 * Real.pi)) *
          (|p.1| ^ (2 * m - 2) / (1 + |p.1| ^ (2 * m)) ^ 2)) := by
      rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
      simp only [Complex.norm_polarCoord_symm, smul_eq_mul]
    _ = (∫ r : ℝ in Ioi 0, ((m : ℝ) ^ 2 / (12 * Real.pi)) *
        (r ^ (2 * m - 1) / (1 + r ^ (2 * m)) ^ 2)) *
        ∫ _ : ℝ in Ioo (-Real.pi) Real.pi, 1 := by
      rw [← setIntegral_prod_mul, Measure.volume_eq_prod]
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      dsimp
      rw [abs_of_pos hp.1, show 2 * m - 1 = (2 * m - 2) + 1 by omega, pow_succ]
      ring
    _ = (m : ℝ) / 12 := by
      rw [integral_const_mul, radial_integral (2 * m) (by omega)]
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
        univ_inter, smul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
      rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp [Real.pi_ne_zero]
      all_goals ring

/-- A=1 and B=1 give the same chart integral after dividing by their
finite normalized chart groups, of orders four and six respectively. -/
theorem normalizedCotangentPowerDensity_orbifoldIntegrals :
    ((∫ z : ℂ, normalizedCotangentPowerDensity 2 z) / 4 = (1 : ℝ) / 24) ∧
    ((∫ z : ℂ, normalizedCotangentPowerDensity 3 z) / 6 = (1 : ℝ) / 24) := by
  rw [integral_normalizedCotangentPowerDensity 2 (by decide),
    integral_normalizedCotangentPowerDensity 3 (by decide)]
  norm_num

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
