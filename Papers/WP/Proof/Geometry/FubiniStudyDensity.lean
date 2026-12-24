import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace WP.Geometry.FubiniStudy

/-- The concrete Fubini–Study area density in the finite complex chart. -/
def fsDensity (z : ℂ) : ℝ := 1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)

theorem fsDensity_pos (z : ℂ) : 0 < fsDensity z := by
  unfold fsDensity
  positivity

theorem fsDensity_continuous : Continuous fsDensity := by
  unfold fsDensity
  exact continuous_const.div (by fun_prop) (fun z => ne_of_gt (by positivity))

theorem fsDensity_integrable : Integrable fsDensity := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume)
    (r := 4) (by norm_num [Complex.finrank_real_complex])
  have h' : Integrable (fun z : ℂ => ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) := by
    convert h using 1
    ext z
    norm_num [Real.rpow_neg, Real.rpow_two]
  convert h'.const_mul Real.pi⁻¹ using 1
  ext z
  simp [fsDensity, one_div, mul_comm]

private theorem radial_hasDerivAt (x : ℝ) :
    HasDerivAt (fun t : ℝ => -(1 + t ^ 2)⁻¹ / 2) (x / (1 + x ^ 2) ^ 2) x := by
  have h := (((hasDerivAt_pow 2 x).const_add 1).inv (by positivity)).neg.div_const 2
  convert h using 1
  dsimp
  ring

private theorem radial_tendsto :
    Tendsto (fun t : ℝ => -(1 + t ^ 2)⁻¹ / 2) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => 1 + t ^ 2) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  simpa using h.inv_tendsto_atTop.neg.div_const 2

private theorem integral_radial :
    ∫ x : ℝ in Ioi 0, x / (1 + x ^ 2) ^ 2 = (1 / 2 : ℝ) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (a := 0) (fun x _ => radial_hasDerivAt x)
    (fun x hx => div_nonneg hx.le (sq_nonneg _)) radial_tendsto
  norm_num at h ⊢
  exact h

theorem integral_fsDensity : ∫ z : ℂ, fsDensity z = 1 := by
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * (1 / (Real.pi * (1 + |p.1| ^ 2) ^ 2)) := by
      rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
      simp only [fsDensity, Complex.norm_polarCoord_symm, smul_eq_mul]
    _ = (∫ r : ℝ in Ioi 0, Real.pi⁻¹ * (r / (1 + r ^ 2) ^ 2)) *
        ∫ _ : ℝ in Ioo (-Real.pi) Real.pi, 1 := by
      rw [← setIntegral_prod_mul, Measure.volume_eq_prod]
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      dsimp
      rw [sq_abs]
      simp [div_eq_mul_inv, mul_comm, mul_left_comm]
    _ = 1 := by
      rw [integral_const_mul, integral_radial]
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
        univ_inter, smul_eq_mul, mul_one]
      rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
      field_simp
      ring

end WP.Geometry.FubiniStudy
