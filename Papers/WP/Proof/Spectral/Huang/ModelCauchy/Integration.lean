import Papers.WP.Proof.Spectral.Huang.ModelCauchy.SourceObjects

/-! True absolute integration in BOTH original variables: the entire
vertical line and the physical finite waist interval(0,S]. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ModelCauchy
open MeasureTheory Set Complex Filter CriticalCountProof ShiftedFourier ActualResolvent ModelZeta ZetaSplit
open FunnelLaplace
open scoped _root_.Topology

def modelContourKernel (b : HuangBump) (sigma v : ℝ) (p : ℝ × ℝ) : ℂ :=
  sourceMultiplierF b ((sigma : ℂ)-Complex.I*(p.1 : ℂ)) /
    ((v : ℂ)-sourceMultiplierF b ((sigma : ℂ)-Complex.I*(p.1 : ℂ))) *
      ((waistWeight p.2 : ℂ)*twoPole (modelExponent p.2) ((sigma : ℂ)-Complex.I*(p.1 : ℂ)))

lemma source_ratio_integrable (b : HuangBump) (sigma v : ℝ)
    (hv : (sourceMultiplierF b (sigma : ℂ)).re < v) :
    Integrable (fun r : ℝ => sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)) /
      ((v : ℂ)-sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)))) := by
  obtain ⟨hM,_hr,hFi,hFb⟩ := actual_source_multiplier_vertical_bound b sigma
  have hh := (geometric_integral_hasSum
    (fun r : ℝ => sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)))
    (fun _ : ℝ => (1 : ℂ)) ((sourceMultiplierF b (sigma : ℂ)).re) 1 v
    hM (by norm_num) hv hFi aestronglyMeasurable_const hFb (fun _ => by simp)).1
  simpa only [mul_one] using hh

lemma model_contour_kernel_integrable (b : HuangBump) (sigma v S : ℝ)
    (hsigma : 1 < sigma) (hv : (sourceMultiplierF b (sigma : ℂ)).re < v) :
    Integrable (modelContourKernel b sigma v) (volume.prod (volume.restrict (Ioc 0 S))) := by
  have hi := source_ratio_integrable b sigma v hv
  have hw : IntegrableOn waistWeight (Ioc 0 S) :=
    waistWeight_continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm : AEStronglyMeasurable (modelContourKernel b sigma v)
      (volume.prod (volume.restrict (Ioc 0 S))) := by
    have hwc : Continuous (fun p : ℝ × ℝ => (waistWeight p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp (waistWeight_continuous.comp continuous_snd)
    exact hi.aestronglyMeasurable.comp_fst.mul
      (hwc.aestronglyMeasurable.mul (actual_two_pole_joint_continuous sigma hsigma).aestronglyMeasurable)
  apply (hi.norm.mul_prod (hw.norm.mul_const (2/(sigma-1)))).mono' hm
  filter_upwards [] with p
  dsimp only [modelContourKernel]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (two_pole_vertical_bound sigma (modelExponent p.2) p.1 hsigma (actual_model_exponent_mem p.2))
      (abs_nonneg _)) (norm_nonneg _)

lemma model_contour_integral_right (b : HuangBump) (sigma v S r : ℝ) (hsigma : 1 < sigma) :
    (∫ s : ℝ in Ioc 0 S, modelContourKernel b sigma v (r,s)) =
      sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)) /
        ((v : ℂ)-sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))) *
          modelIntegral S ((sigma : ℂ)-Complex.I*(r : ℂ)) := by
  unfold modelIntegral
  simp_rw [actual_model_integrand_two_pole sigma r _ hsigma]
  change (∫ s : ℝ in Ioc 0 S,
    (sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)) /
      ((v : ℂ)-sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)))) *
      ((waistWeight s : ℂ)*twoPole (modelExponent s) ((sigma : ℂ)-Complex.I*(r : ℂ)))) = _
  exact integral_const_mul _ _

lemma model_contour_integral_left (b : HuangBump) (sigma v s : ℝ)
    (hsigma : 1 < sigma) (hv : (sourceMultiplierF b (sigma : ℂ)).re < v) :
    ((1/(2*Real.pi) : ℝ) : ℂ) * (∫ r : ℝ, modelContourKernel b sigma v (r,s)) =
      (waistWeight s : ℂ) *
        (sourceMultiplierF b (modelExponent s : ℂ)/
          ((v : ℂ)-sourceMultiplierF b (modelExponent s : ℂ))) := by
  have heq : (fun r : ℝ => modelContourKernel b sigma v (r,s)) =
      (fun r : ℝ => (waistWeight s : ℂ) *
        (sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)) /
          ((v : ℂ)-sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))) *
            twoPole (modelExponent s) ((sigma : ℂ)-Complex.I*(r : ℂ)))) := by
    funext r
    dsimp only [modelContourKernel]
    ring
  rw [heq, integral_const_mul]
  have hh := (actual_fixed_model_cauchy b sigma (modelExponent s) v hsigma (actual_model_exponent_mem s) hv).2
  calc
    _ = (waistWeight s : ℂ) * (((1/(2*Real.pi) : ℝ) : ℂ) *
      (∫ r : ℝ, sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)) /
        ((v : ℂ)-sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))) *
          twoPole (modelExponent s) ((sigma : ℂ)-Complex.I*(r : ℂ)))) := by ring
    _ = _ := by rw [hh]

end WP.V5.Spectral.ModelCauchy
