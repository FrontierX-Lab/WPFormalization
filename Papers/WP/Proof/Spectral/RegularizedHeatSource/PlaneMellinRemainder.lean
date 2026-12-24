import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneDensity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Moments.ComplexMGF

/-! The analytic remainder after removing the Euclidean leading term of
the unshifted hyperbolic-plane Mellin density. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory ProbabilityTheory Real WP.Task2.CoefficientsWindows
open scoped _root_.Topology ENNReal NNReal

/-- The absolute density of the exponentially decaying correction to
the hyperbolic-plane Plancherel factor on the positive spectral axis. -/
def planeFermiWeight (r : ℝ) : ℝ := r/(exp (2*Real.pi*r)+1)

private def planeEnergy (r : ℝ) : ℝ := 1/4+r^2

private def planePositiveSpectralMeasure : Measure ℝ := (volume:Measure ℝ).restrict (Ioi 0)

private def planeFermiMeasure : Measure ℝ :=
  planePositiveSpectralMeasure.withDensity (fun r => (Real.toNNReal (planeFermiWeight r):ℝ≥0∞))

private theorem plane_energy_pos (r : ℝ) : 0 < planeEnergy r := by unfold planeEnergy; positivity

theorem plane_fermi_weight_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ planeFermiWeight r := by
  unfold planeFermiWeight
  positivity

theorem plane_fermi_weight_le {r : ℝ} (hr : 0 ≤ r) :
    planeFermiWeight r ≤ r*exp (-(2*Real.pi)*r) := by
  unfold planeFermiWeight
  rw [show -(2*Real.pi)*r=-(2*Real.pi*r) by ring,Real.exp_neg,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hr (Real.exp_pos _) (le_add_of_nonneg_right zero_le_one)

private theorem plane_fermi_weight_measurable : Measurable planeFermiWeight := by
  unfold planeFermiWeight
  fun_prop

private theorem plane_fermi_has_all_mellin_moments (s : ℝ) :
    Integrable (fun r => exp (s*(-log (planeEnergy r)))) planeFermiMeasure := by
  have hM : AEMeasurable (fun r => Real.toNNReal (planeFermiWeight r)) planePositiveSpectralMeasure :=
    continuous_real_toNNReal.measurable.comp_aemeasurable plane_fermi_weight_measurable.aemeasurable
  unfold planeFermiMeasure
  rw [integrable_withDensity_iff_integrable_smul₀ hM]
  let m := 1+2*|s|
  let C := exp (|s| *(log 4+2*log m))
  have hm : (1:ℝ) ≤ m := by dsimp [m]; linarith [abs_nonneg s]
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hG : IntegrableOn (fun r : ℝ => C*(r*exp (-(2*Real.pi-1)*r))) (Ioi 0) := by
    have hb : 0 < 2*Real.pi-1 := by linarith [Real.pi_gt_three]
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (b:=2*Real.pi-1) (p:=1) (s:=1)
      (by norm_num) one_pos hb
    change Integrable _ (volume.restrict (Ioi (0:ℝ)))
    simpa only [Real.rpow_one] using h.const_mul C
  refine hG.mono' (hM.aestronglyMeasurable.smul (by
    unfold planeEnergy
    exact (by fun_prop : Measurable (fun r : ℝ => exp (s*(-log (1/4+r^2))))).aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hr
  have hF0 := plane_fermi_weight_nonneg hr0.le
  have hL : |log (planeEnergy r)| ≤ log 4+2*log (1+r) := by
    have hLo : -log 4 ≤ log (planeEnergy r) := by
      rw [←Real.log_inv]
      exact Real.log_le_log (by norm_num) (by unfold planeEnergy; nlinarith)
    have hHi : log (planeEnergy r) ≤ 2*log (1+r) := by
      have he : log ((1+r)^2)=2*log (1+r) := by simp [Real.log_pow]
      rw [←he]
      exact Real.log_le_log (plane_energy_pos r) (by unfold planeEnergy; nlinarith)
    have h4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    have hR := Real.log_nonneg (by linarith : (1:ℝ) ≤ 1+r)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hLog : log (1+r) ≤ log m+r/m := by
    have h₁ : 0 < 1+r/m := by positivity
    have h₂ : 1+r ≤ m*(1+r/m) := by
      rw [mul_add,mul_one,show m*(r/m)=r by field_simp]
      linarith
    have h₃ := Real.log_le_log (by positivity : 0 < 1+r) h₂
    rw [Real.log_mul hm0.ne' h₁.ne'] at h₃
    linarith [Real.log_le_sub_one_of_pos h₁]
  have hLin : |s| *(2*(r/m)) ≤ r := by
    have hK : (2*|s|)/m ≤ 1 := (div_le_iff₀ hm0).2 (by dsimp [m]; linarith)
    have h := mul_le_of_le_one_right hr0.le hK
    convert h using 1
    ring
  have hComp : s*(-log (planeEnergy r)) ≤ |s| *(log 4+2*log m)+r := calc
    _ ≤ |s| *|log (planeEnergy r)| := by
      simpa only [abs_mul,abs_neg] using le_abs_self (s*(-log (planeEnergy r)))
    _ ≤ |s| *(log 4+2*log (1+r)) := mul_le_mul_of_nonneg_left hL (abs_nonneg _)
    _ ≤ |s| *(log 4+2*(log m+r/m)) := by gcongr
    _ ≤ _ := by linarith only [hLin]
  have hExp : exp (s*(-log (planeEnergy r))) ≤ C*exp r := by
    unfold C
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr hComp
  change ‖Real.toNNReal (planeFermiWeight r) • exp (s*(-log (planeEnergy r)))‖ ≤ _
  rw [NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _ hF0,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hF0 (Real.exp_pos _).le)]
  calc
    _ ≤ (r*exp (-(2*Real.pi)*r))*(C*exp r) :=
      mul_le_mul (plane_fermi_weight_le hr0.le) hExp (Real.exp_pos _).le (by positivity)
    _ = _ := by
      rw [show r*exp (-(2*Real.pi)*r)*(C*exp r) = C*(r*(exp (-(2*Real.pi)*r)*exp r)) by ring,
        ←Real.exp_add,show -(2*Real.pi)*r+r=-(2*Real.pi-1)*r by ring]

private theorem plane_fermi_integrable_exp_set :
    integrableExpSet (fun r => -log (planeEnergy r)) planeFermiMeasure=univ := by
  apply eq_univ_of_forall
  intro s
  exact plane_fermi_has_all_mellin_moments s

/-- The exact Fermi correction term, with the common factor -1/Real.pi
left outside. The argument w is the Mellin parameter. -/
def planeFermiMellin (w : ℂ) : ℂ :=
  ∫ r in Ioi (0:ℝ), Complex.exp (-w*(log (1/4+r^2):ℝ))*(planeFermiWeight r:ℂ)

private theorem plane_fermi_mellin_eq_mgf (w : ℂ) :
    planeFermiMellin w = complexMGF (fun r => -log (planeEnergy r)) planeFermiMeasure w := by
  have hM : AEMeasurable (fun r => Real.toNNReal (planeFermiWeight r)) planePositiveSpectralMeasure :=
    continuous_real_toNNReal.measurable.comp_aemeasurable plane_fermi_weight_measurable.aemeasurable
  unfold planeFermiMellin complexMGF planeFermiMeasure
  rw [integral_withDensity_eq_integral_smul₀ hM]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hr
  simp only [NNReal.smul_def,Complex.real_smul,Real.coe_toNNReal _ (plane_fermi_weight_nonneg hr0.le),
    Complex.ofReal_neg,mul_neg,neg_mul,planeEnergy,mul_comm]

/-- After removing the explicit elementary pole, the plane's spectral
Mellin correction is entire. -/
theorem plane_fermi_mellin_entire (w : ℂ) : AnalyticAt ℂ planeFermiMellin w := by
  have h : w.re∈interior (integrableExpSet (fun r => -log (planeEnergy r)) planeFermiMeasure) := by
    rw [plane_fermi_integrable_exp_set,interior_univ]
    exact mem_univ _
  apply (analyticAt_complexMGF h).congr
  exact Eventually.of_forall (fun z=>(plane_fermi_mellin_eq_mgf z).symm)

/-- The derivative of the entire spectral correction is the exact
convergent logarithmic Fermi integral. -/
theorem plane_fermi_mellin_deriv_zero :
    HasDerivAt planeFermiMellin
      (Complex.ofReal (∫ r in Ioi (0:ℝ), -log (1/4+r^2)*planeFermiWeight r)) 0 := by
  have h : (0:ℂ).re∈interior (integrableExpSet (fun r => -log (planeEnergy r)) planeFermiMeasure) := by
    rw [plane_fermi_integrable_exp_set,interior_univ]
    exact mem_univ _
  have hM : AEMeasurable (fun r => Real.toNNReal (planeFermiWeight r)) planePositiveSpectralMeasure :=
    continuous_real_toNNReal.measurable.comp_aemeasurable plane_fermi_weight_measurable.aemeasurable
  have hD := hasDerivAt_complexMGF h
  simp only [zero_mul,Complex.exp_zero,mul_one] at hD
  have hEq : (∫ r, (((-log (planeEnergy r)):ℝ):ℂ) ∂planeFermiMeasure)=
      Complex.ofReal (∫ r in Ioi (0:ℝ), -log (1/4+r^2)*planeFermiWeight r) := by
    unfold planeFermiMeasure
    rw [integral_withDensity_eq_integral_smul₀ hM,←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    simp only [NNReal.smul_def,Complex.real_smul,Real.coe_toNNReal _ (plane_fermi_weight_nonneg hr0.le),
      Complex.ofReal_mul,planeEnergy,mul_comm]
  rw [hEq] at hD
  exact hD.congr_of_eventuallyEq (Eventually.of_forall plane_fermi_mellin_eq_mgf)

theorem plane_fermi_weight_integrable : IntegrableOn planeFermiWeight (Ioi 0) := by
  have hM : AEMeasurable (fun r => Real.toNNReal (planeFermiWeight r)) planePositiveSpectralMeasure :=
    continuous_real_toNNReal.measurable.comp_aemeasurable plane_fermi_weight_measurable.aemeasurable
  have h := plane_fermi_has_all_mellin_moments 0
  unfold planeFermiMeasure at h
  rw [integrable_withDensity_iff_integrable_smul₀ hM] at h
  apply h.congr
  filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioi] with r hr
  simp only [zero_mul,Real.exp_zero,NNReal.smul_def,smul_eq_mul,mul_one,
    Real.coe_toNNReal _ (plane_fermi_weight_nonneg (show 0≤r from (show 0<r from hr).le))]

private theorem tanh_eq_fermi (x : ℝ) :
    Real.tanh x=1-2/(exp (2*x)+1) := by
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,Real.exp_neg,
    show 2*x=x+x by ring,Real.exp_add]
  have hE := (Real.exp_pos x).ne'
  have hDen : (Real.exp x)^2+1≠0 := by positivity
  have hSum : Real.exp x+(Real.exp x)⁻¹≠0 := by positivity
  field_simp
  ring

/-- Exact positive-energy decomposition of the original unshifted heat
density into the elementary pole term and its finite Fermi correction. -/
theorem plane_heat_fermi_decomposition (t : ℝ) (ht : 0<t) :
    hyperbolicPlaneHeatDensity (t:ℂ) =
      Complex.exp (-(t:ℂ)/4)/(4*(Real.pi:ℂ)*(t:ℂ)) -
      (1/(Real.pi:ℂ))*∫ r in Ioi (0:ℝ),
        Complex.exp (-(t:ℂ)*((1/4+(r:ℝ)^2:ℝ):ℂ))*(planeFermiWeight r:ℂ) := by
  let f (r : ℝ) := Complex.exp (-(t:ℂ)*((1/4:ℂ)+(r:ℂ)^2))*(r:ℂ)*Complex.tanh (Real.pi*r)
  let g (r : ℝ) := Complex.exp (-(t:ℂ)*((1/4:ℂ)+(r:ℂ)^2))*(r:ℂ)
  let k (r : ℝ) := Complex.exp (-(t:ℂ)*((1/4+(r:ℝ)^2:ℝ):ℂ))*(planeFermiWeight r:ℂ)
  have ht' : 0<(t:ℂ).re := by simpa only [Complex.ofReal_re] using ht
  have hf : Integrable f := plane_heat_integrand_integrable (t:ℂ) ht'
  have hEven (r : ℝ) : f (-r)=f r := by
    unfold f
    push_cast
    rw [neg_sq, mul_neg (Real.pi:ℂ), Complex.tanh_neg]
    ring
  have hSplit : (∫ r,f r)=2*(∫ r in Ioi (0:ℝ),f r) := by
    have h := integral_comp_neg_Ioi (0:ℝ) f
    simp only [hEven,neg_zero] at h
    rw [←integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hf,compl_Ioi,←h,two_mul]
  have hG (r : ℝ) : g r=Complex.exp (-(t:ℂ)/4)*((r:ℂ)*Complex.exp (-(t:ℂ)*(r:ℂ)^2)) := by
    unfold g
    rw [show -(t:ℂ)*((1/4:ℂ)+(r:ℂ)^2)=-(t:ℂ)/4+(-(t:ℂ)*(r:ℂ)^2) by ring,Complex.exp_add]
    ring
  have hg : IntegrableOn g (Ioi 0) := by
    have h : IntegrableOn (fun r : ℝ => Complex.exp (-(t:ℂ)/4)*
        ((r:ℂ)*Complex.exp (-(t:ℂ)*(r:ℂ)^2))) (Ioi 0) :=
      (integrable_mul_cexp_neg_mul_sq ht').integrableOn.const_mul _
    exact h.congr_fun (fun r _=>(hG r).symm) measurableSet_Ioi
  have hk : IntegrableOn k (Ioi 0) := by
    apply plane_fermi_weight_integrable.mono'
    · unfold k planeFermiWeight
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioi] with r hr
      have hr0 : 0<r := hr
      unfold k
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (plane_fermi_weight_nonneg hr0.le)]
      simp only [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
        Complex.ofReal_im,neg_zero,mul_zero,sub_zero]
      exact mul_le_of_le_one_left (plane_fermi_weight_nonneg hr0.le)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (by positivity)))
  have hAt (r : ℝ) : f r=g r-2*k r := by
    have hR : r*Real.tanh (Real.pi*r)=r-2*planeFermiWeight r := by
      rw [tanh_eq_fermi]
      unfold planeFermiWeight
      rw [←mul_assoc (2:ℝ) Real.pi r]
      ring
    have hC : (r:ℂ)*Complex.tanh (Real.pi*r)=(r:ℂ)-2*(planeFermiWeight r:ℂ) := by
      rw [tanh_pi_mul_real]
      exact_mod_cast hR
    unfold f g k
    push_cast
    rw [mul_assoc,hC]
    ring
  unfold hyperbolicPlaneHeatDensity
  change _*(∫ r,f r)=_
  rw [hSplit]
  simp_rw [hAt]
  rw [integral_sub hg (hk.const_mul 2),integral_const_mul]
  simp_rw [hG]
  rw [integral_const_mul,integral_mul_cexp_neg_mul_sq ht']
  change _=_-(1/(Real.pi:ℂ))*∫ r in Ioi (0:ℝ), k r
  have htc : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpc : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp
  ring

end WP.V5.Stage1.RegularizedHeat
