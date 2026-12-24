import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiParameter
import Mathlib.MeasureTheory.Function.Jacobian

/-! Local square integrability from the real area formula. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set Metric Complex
open scoped ENNReal Topology ContDiff
namespace WP.Analysis.PlanarRegularity.Beltrami

theorem jac (f : ℂ → ℂ) (z : ℂ) :
    ‖dz f z‖ ^ 2 - ‖dbar f z‖ ^ 2 = 4 * (fderiv ℝ f z).det := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, normSq_apply, dz, dbar]
  ring

theorem coeff_norm (μ : Coeff) : ∀ᵐ z, ‖μ z‖ ≤ ‖μ‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (μ : ℂ → ℂ)) (μ := volume)] with z hz
  rw [← enorm_le_iff_norm_le, Lp.enorm_def, eLpNorm_exponent_top]
  · exact hz
  · exact Lp.aestronglyMeasurable μ

theorem area_energy {f : ℂ → ℂ} {U : Set ℂ} (hs : MeasurableSet U)
    (h : ∀ z ∈ U, ContDiffAt ℝ 1 f z)
    (hi : InjOn f U) (hb : Bornology.IsBounded (f '' U))
    {μ : Coeff} (hn : ‖μ‖ < 1 / 2)
    (he : ∀ᵐ z, dbar f z = μ z * dz f z) :
    MemLp (dz f) 2 (volume.restrict U) ∧ MemLp (dbar f) 2 (volume.restrict U) := by
  have hd : ContinuousOn (fderiv ℝ f) U := fun z hz =>
    ((h z hz).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hv : AEStronglyMeasurable (dz f) (volume.restrict U) :=
    ((hd.clm_apply continuousOn_const).sub
      (continuousOn_const.mul (hd.clm_apply continuousOn_const))).aestronglyMeasurable hs
  have hw : AEStronglyMeasurable (dbar f) (volume.restrict U) :=
    ((hd.clm_apply continuousOn_const).add
      (continuousOn_const.mul (hd.clm_apply continuousOn_const))).aestronglyMeasurable hs
  have ht : Integrable (fun z => |(fderiv ℝ f z).det|) (volume.restrict U) := by
    have he' (z : ℂ) (hz : z ∈ U) := ((h z hz).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt (s := U)
    have hk := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
      he' hi (fun _ => (1 : ℝ))).mp (integrableOn_const hb.measure_lt_top.ne)
    simpa only [smul_eq_mul, mul_one, IntegrableOn] using hk
  have hc : ∀ᵐ z ∂(volume.restrict U), ‖dbar f z‖ ≤ 1 / 2 * ‖dz f z‖ := by
    apply ae_restrict_of_ae
    filter_upwards [he, coeff_norm μ] with z hz hz'
    rw [hz, norm_mul]
    exact mul_le_mul_of_nonneg_right (hz'.trans hn.le) (norm_nonneg _)
  have hp : MemLp (dz f) 2 (volume.restrict U) := by
    apply (memLp_two_iff_integrable_sq_norm hv).mpr
    refine (ht.const_mul 8).mono' (by simpa only [sq] using! hv.norm.mul hv.norm) ?_
    filter_upwards [hc] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [jac f z, le_abs_self (fderiv ℝ f z).det,
      pow_le_pow_left₀ (norm_nonneg _) hz 2]
  refine ⟨hp, hp.mono hw ?_⟩
  filter_upwards [hc] with z hz
  linarith [norm_nonneg (dz f z)]

end WP.Analysis.PlanarRegularity.Beltrami
