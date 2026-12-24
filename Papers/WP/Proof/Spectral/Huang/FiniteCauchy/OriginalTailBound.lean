import Papers.WP.Proof.Spectral.Huang.FiniteCauchy.Rectangle
import Papers.WP.Proof.Spectral.Funnel.ComplexLaplace.Representation

/-! H is bounded only on the ORIGINAL absolutely convergent vertical line,
by the proved positive-measure A bound and explicit finite-waist model. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.FiniteCauchy
open MeasureTheory Set Complex Filter CriticalCountProof ShiftedFourier ActualResolvent ModelCauchy ModelZeta ZetaSplit
open FunnelLaplace ComplexLaplace PositiveOrbital IntegratedAnalytic
open WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology CompactlySupported

lemma model_integral_vertical_bound (S sigma : ℝ) (hsigma : 1 < sigma) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ,
      ‖modelIntegral S ((sigma : ℂ)-Complex.I*(r : ℂ))‖ ≤ K := by
  have hw : IntegrableOn waistWeight (Ioc 0 S) :=
    waistWeight_continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let W : ℝ := ∫ s : ℝ in Ioc 0 S, |waistWeight s|
  have hW : 0 ≤ W := integral_nonneg (fun s => abs_nonneg _)
  have hK0 : 0 ≤ W*(2/(sigma-1)) := mul_nonneg hW (by positivity)
  refine ⟨W*(2/(sigma-1))+1, by linarith, ?_⟩
  intro r
  have hc : Continuous (fun s : ℝ => (waistWeight s : ℂ)*
      twoPole (modelExponent s) ((sigma : ℂ)-Complex.I*(r : ℂ))) := by
    have hline : Continuous (fun s : ℝ => (r,s)) := continuous_const.prodMk continuous_id
    have htwo := (actual_two_pole_joint_continuous sigma hsigma).comp hline
    have hct := (Complex.continuous_ofReal.comp waistWeight_continuous).fun_mul htwo
    simpa only [Function.comp_apply] using hct
  have hi : IntegrableOn (modelIntegrand ((sigma : ℂ)-Complex.I*(r : ℂ))) (Ioc 0 S) := by
    have hh : IntegrableOn (fun s : ℝ => (waistWeight s : ℂ)*
        twoPole (modelExponent s) ((sigma : ℂ)-Complex.I*(r : ℂ))) (Ioc 0 S) :=
      (hc.integrableOn_Icc (a := (0 : ℝ)) (b := S)).mono_set Ioc_subset_Icc_self
    have heq : modelIntegrand ((sigma : ℂ)-Complex.I*(r : ℂ)) =
        (fun s : ℝ => (waistWeight s : ℂ)*twoPole (modelExponent s) ((sigma : ℂ)-Complex.I*(r : ℂ))) :=
      funext (fun s => actual_model_integrand_two_pole sigma r s hsigma)
    rw [heq]
    exact hh
  have hbound (s : ℝ) : ‖modelIntegrand ((sigma : ℂ)-Complex.I*(r : ℂ)) s‖ ≤
      |waistWeight s| *(2/(sigma-1)) := by
    rw [actual_model_integrand_two_pole sigma r s hsigma, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (two_pole_vertical_bound sigma (modelExponent s) r hsigma (actual_model_exponent_mem s)) (abs_nonneg _)
  calc
    _ ≤ ∫ s : ℝ in Ioc 0 S, ‖modelIntegrand ((sigma : ℂ)-Complex.I*(r : ℂ)) s‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ in Ioc 0 S, |waistWeight s| *(2/(sigma-1)) :=
      integral_mono hi.norm (hw.norm.mul_const _) hbound
    _ = W*(2/(sigma-1)) := integral_mul_const _ _
    _ ≤ _ := by linarith

/-- Internally used exact source comparison. The public consumer produces
mu and its compact pairing from the genuine original source. -/
lemma actual_original_h_vertical_bound (mu : Measure ℝ) [IsLocallyFiniteMeasure mu]
    (hmu : ∀ phi : C_c(ℝ,ℝ), (∫ u : ℝ, phi u ∂mu)=orbitalPairing phi)
    (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z) (S sigma : ℝ)
    (hsigma : 1 < sigma)
    (hSplit : ∀ z : ℂ, 1 < z.re → actualA Z z=modelIntegral S z+splitRemainder Z S z) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ,
      ‖splitRemainder Z S ((sigma : ℂ)-Complex.I*(r : ℂ))‖ ≤ K := by
  obtain ⟨KM,hKM,hmodel⟩ := model_integral_vertical_bound S sigma hsigma
  have hKA : 0 ≤ (actualA Z (sigma : ℂ)).re :=
    (norm_nonneg (actualA Z (sigma : ℂ))).trans (actual_A_vertical_bound mu hmu Z hZ (sigma : ℂ) hsigma)
  refine ⟨(actualA Z (sigma : ℂ)).re+KM, by linarith, ?_⟩
  intro r
  have hz : 1 < ((sigma : ℂ)-Complex.I*(r : ℂ)).re := by
    simpa only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero] using hsigma
  have hA := actual_A_vertical_bound mu hmu Z hZ _ hz
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero] at hA
  have he : splitRemainder Z S ((sigma : ℂ)-Complex.I*(r : ℂ)) =
      actualA Z ((sigma : ℂ)-Complex.I*(r : ℂ))-
        modelIntegral S ((sigma : ℂ)-Complex.I*(r : ℂ)) := by
    rw [hSplit _ hz]
    ring
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add hA (hmodel r))

end WP.V5.Spectral.FiniteCauchy
