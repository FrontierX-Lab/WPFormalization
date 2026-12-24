import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneFermiLogarithm
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneFermiBoseMellin
import Mathlib.Probability.Moments.ComplexMGF

/-! Evaluation of the original unshifted logarithmic plane integral,
with the Mellin identity first proved in the convergent half-plane. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory ProbabilityTheory Real WP.Task2.CoefficientsWindows
open scoped _root_.Topology ENNReal NNReal

private theorem plane_fermi_cosine_integrable (u : ℝ) :
    IntegrableOn (fun r : ℝ=>cos (u*r)*planeFermiWeight r) (Ioi 0) := by
  refine plane_fermi_weight_integrable.mono' (by unfold planeFermiWeight; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with r hr
  have hr₀ : 0<r := hr
  have hn := plane_fermi_weight_nonneg hr₀.le
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
  exact mul_le_of_le_one_left hn (Real.abs_cos_le_one _)

private theorem plane_fermi_log_kernel_elementary (u : ℝ) (hu : 0<u) :
    planeFermiLogKernel u=exp (-u/2)/24 + exp (-u/2)/u^2-planeBoseLogKernel u := by
  unfold planeFermiLogKernel
  simp_rw [sub_mul,one_mul]
  rw [integral_sub plane_fermi_weight_integrable (plane_fermi_cosine_integrable u),
    plane_fermi_first_moment,plane_fermi_cosine_exact u hu]
  let x := exp (u/2)
  have hx : 1<x := Real.one_lt_exp_iff.mpr (by positivity)
  have hx0 : 0<x := zero_lt_one.trans hx
  have hx1 : x^2-1≠0 := by nlinarith
  have hx2 : x-x⁻¹≠0 := by
    rw [ne_eq,sub_eq_zero,←one_div]
    intro he
    have he' := (eq_div_iff hx0.ne').mp he
    nlinarith
  have hE : exp u=x^2 := by unfold x; rw [pow_two,←Real.exp_add]; congr 1; ring
  have hEn : exp (-u/2)=x⁻¹ := by rw [show -u/2=-(u/2) by ring,Real.exp_neg]
  have hS : sinh (u/2)=(x-x⁻¹)/2 := by rw [Real.sinh_eq,Real.exp_neg]
  have hC : cosh (u/2)=(x+x⁻¹)/2 := by rw [Real.cosh_eq,Real.exp_neg]
  unfold planeBoseLogKernel
  rw [hE,hEn,hS,hC]
  field_simp
  ring

/-- The actual damped cosine Mellin transform used in the normalization. -/
def planeFermiLogMellin (s : ℂ) : ℂ :=
  ∫ u in Ioi (0:ℝ), (u:ℂ)^(s-1)*(planeFermiLogKernel u:ℂ)

private def planeCosineMellinDensity (u : ℝ) : ℝ := planeFermiLogKernel u/u

private def planeCosineMellinMeasure : Measure ℝ :=
  ((volume:Measure ℝ).restrict (Ioi 0)).withDensity
    (fun u=>(Real.toNNReal (planeCosineMellinDensity u):ℝ≥0∞))

private theorem plane_cosine_density_measurable : Measurable planeCosineMellinDensity :=
  plane_fermi_log_kernel_measurable.div measurable_id

private theorem plane_cosine_density_integrable (s : ℝ) (hs : -1<s) :
    Integrable (fun u=>exp (s*log u)) planeCosineMellinMeasure := by
  have hM : AEMeasurable (fun u=>Real.toNNReal (planeCosineMellinDensity u))
      ((volume:Measure ℝ).restrict (Ioi 0)) :=
    continuous_real_toNNReal.measurable.comp_aemeasurable plane_cosine_density_measurable.aemeasurable
  unfold planeCosineMellinMeasure
  rw [integrable_withDensity_iff_integrable_smul₀ hM]
  let C := ∫ r in Ioi (0:ℝ), r*planeFermiWeight r
  have hI : IntegrableOn (fun u : ℝ=>2*C*(u^s*exp (-u/2))) (Ioi 0) := by
    have h : IntegrableOn (fun u : ℝ=>u^s*exp (-(1/2:ℝ)*u^(1:ℝ))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos (by norm_num)
    change Integrable _ (volume.restrict (Ioi (0:ℝ)))
    simpa only [Real.rpow_one,show ∀ u : ℝ, -(1/2:ℝ)*u=-u/2 by intro u; ring] using h.const_mul (2*C)
  refine hI.mono' (hM.aestronglyMeasurable.smul (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with u hu
  have hu₀ : 0<u := hu
  have h := plane_fermi_log_kernel_bound u hu₀
  have hN : 0≤planeCosineMellinDensity u := div_nonneg h.1 hu₀.le
  have hB : planeCosineMellinDensity u≤2*exp (-u/2)*C := by
    unfold planeCosineMellinDensity
    apply (div_le_iff₀ hu₀).mpr
    exact h.2.trans_eq (by unfold C; ring)
  rw [NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _ hN,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hN (Real.exp_pos _).le),
    show exp (s*log u)=u^s by rw [Real.rpow_def_of_pos hu₀,mul_comm]]
  exact (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hu₀.le _)).trans_eq (by ring)

private theorem plane_cosine_mellin_eq_mgf (s : ℂ) :
    planeFermiLogMellin s=complexMGF Real.log planeCosineMellinMeasure s := by
  have hM : AEMeasurable (fun u=>Real.toNNReal (planeCosineMellinDensity u))
      ((volume:Measure ℝ).restrict (Ioi 0)) :=
    continuous_real_toNNReal.measurable.comp_aemeasurable plane_cosine_density_measurable.aemeasurable
  unfold planeFermiLogMellin complexMGF planeCosineMellinMeasure
  rw [integral_withDensity_eq_integral_smul₀ hM]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with u hu
  have hu₀ : 0<u := hu
  have hN : 0≤planeCosineMellinDensity u :=
    div_nonneg (plane_fermi_log_kernel_bound u hu₀).1 hu₀.le
  rw [NNReal.smul_def,Complex.real_smul,Real.coe_toNNReal _ hN]
  unfold planeCosineMellinDensity
  rw [Complex.ofReal_div,Complex.cpow_sub s 1 (Complex.ofReal_ne_zero.mpr hu₀.ne'),Complex.cpow_one,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu₀.ne') s,←Complex.ofReal_log hu₀.le,
    mul_comm (log u:ℂ) s]
  ring

/-- The genuine damped Fermi Mellin transform is holomorphic through zero. -/
theorem plane_fermi_log_mellin_analytic {s : ℂ} (hs : -1<s.re) :
    AnalyticAt ℂ planeFermiLogMellin s := by
  have hSub : Ioi (-1:ℝ)⊆integrableExpSet Real.log planeCosineMellinMeasure :=
    fun r hr=>plane_cosine_density_integrable r hr
  have hm : s.re∈interior (integrableExpSet Real.log planeCosineMellinMeasure) :=
    interior_mono hSub (by rw [isOpen_Ioi.interior_eq]; exact hs)
  exact (analyticAt_complexMGF hm).congr
    (Eventually.of_forall (fun z=>(plane_cosine_mellin_eq_mgf z).symm))

private theorem half_damped_mellin (s : ℂ) (hs : 0<s.re) :
    IntegrableOn (fun u : ℝ=>(u:ℂ)^(s-1)*(exp (-u/2):ℂ)) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), (u:ℂ)^(s-1)*(exp (-u/2):ℂ)) =
      Complex.exp (-s*(Real.log (1/2:ℝ):ℂ))*Complex.Gamma s := by
  have h : IntegrableOn (fun u : ℝ=>u^(s.re-1)*exp (-u/2)) (Ioi 0) := by
    have h' := integrableOn_rpow_mul_exp_neg_mul_rpow (b:=1/2) (p:=1)
      (show -1<s.re-1 by linarith) one_pos (by norm_num)
    simpa only [Real.rpow_one,show ∀ u : ℝ, -(1/2:ℝ)*u=-u/2 by intro u; ring] using h'
  refine ⟨h.mono' (by fun_prop) ?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with u hu
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (show 0<u from hu),Complex.sub_re,Complex.one_re,
      Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
  · have he := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs (r:=1/2) (by norm_num)
    change (∫ u : ℝ in Ioi 0, (u:ℂ)^(s-1)*(exp (-u/2):ℂ))=_
    convert he using 1
    · congr 1
      funext u
      push_cast
      ring_nf
    · congr 1
      have hP : (1/(↑(1/2:ℝ):ℂ))=(2:ℂ) := by norm_num
      rw [hP,Complex.cpow_def_of_ne_zero two_ne_zero,←Complex.ofReal_ofNat,
        ←Complex.ofReal_log (by norm_num : (0:ℝ)≤2)]
      have hL : Real.log (1/2:ℝ) = -Real.log 2 := by rw [one_div,Real.log_inv]
      rw [hL]
      push_cast
      congr 1
      ring

/-- Equality with the genuine Dirichlet-side Mellin expression on the
entire original convergent half-plane for the separated scalar terms. -/
theorem plane_fermi_log_mellin_high (s : ℂ) (hs : 2<s.re) :
    planeFermiLogMellin s=Complex.Gamma s*planeFermiScalarBracket s := by
  have hs' : 0<(s-2).re := by
    rw [Complex.sub_re,show (2:ℂ).re=2 by norm_num]
    linarith
  have hs₀ : 0<s.re := by linarith
  obtain ⟨hA,hAeq⟩ := half_damped_mellin s hs₀
  obtain ⟨hB,hBeq⟩ := half_damped_mellin (s-2) hs'
  have hC := plane_bose_log_mellin_integrable s hs
  have hEq (u : ℝ) (hu : u∈Ioi (0:ℝ)) :
      (u:ℂ)^(s-1)*(planeFermiLogKernel u:ℂ) =
        (1/24)*((u:ℂ)^(s-1)*(exp (-u/2):ℂ)) +
          (u:ℂ)^((s-2)-1)*(exp (-u/2):ℂ) -
          (u:ℂ)^(s-1)*(planeBoseLogKernel u:ℂ) := by
    rw [plane_fermi_log_kernel_elementary u hu]
    have hz : (u:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (show 0<u from hu).ne'
    have hP : (u:ℂ)^((s-2)-1)=(u:ℂ)^(s-1)/(u:ℂ)^(2:ℕ) := by
      rw [show s-2-1=s-1-2 by ring,Complex.cpow_sub (s-1) 2 hz]
      simp
    rw [hP]
    push_cast
    ring
  have hSub := integral_sub ((hA.const_mul (1/24:ℂ)).add hB) hC
  have hAdd := integral_add (hA.const_mul (1/24:ℂ)) hB
  simp only [Pi.add_apply] at hSub
  unfold planeFermiLogMellin
  rw [setIntegral_congr_fun measurableSet_Ioi hEq,hSub,hAdd,
    integral_const_mul,hAeq,hBeq,plane_bose_log_mellin s hs]
  have hf₂ : s-2≠0 := by
    intro he
    rw [he,Complex.zero_re] at hs'
    exact (lt_irrefl _ hs')
  have hf₁ : s-1≠0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re,Complex.one_re,Complex.zero_re] at hr
    linarith
  have hg₂ := Complex.Gamma_add_one (s-2) hf₂
  have hg₁ := Complex.Gamma_add_one (s-1) hf₁
  rw [show s-2+1=s-1 by ring] at hg₂
  rw [sub_add_cancel,hg₂] at hg₁
  unfold planeFermiScalarBracket
  rw [show -(s-2)=2-s by ring,hg₁]
  field_simp
  ring

private theorem plane_fermi_scalar_bracket_differentiable {s : ℂ}
    (h₁ : s≠1) (h₂ : s≠2) : DifferentiableAt ℂ planeFermiScalarBracket s := by
  let l : ℂ := (Real.log (1/2:ℝ):ℂ)
  have hN₁ : DifferentiableAt ℂ (fun w : ℂ=>Complex.exp (-w*l)/24) s := by fun_prop
  have hN₂ : DifferentiableAt ℂ (fun w : ℂ=>Complex.exp ((2-w)*l)) s := by fun_prop
  have hD : DifferentiableAt ℂ (fun w : ℂ=>(w-1)*(w-2)) s := by fun_prop
  have hζ₁ : DifferentiableAt ℂ (fun w : ℂ=>riemannZeta (w-1)) s := by
    have h : s-1≠1 := fun he=>h₂ (by linear_combination he)
    exact (differentiableAt_riemannZeta h).comp s
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ=>w-1) s)
  have hζ₂ := differentiableAt_riemannZeta h₁
  exact (((hN₁.add (hN₂.div hD (mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂)))).sub hζ₁).add
    (hζ₂.div_const 2))

private theorem plane_fermi_log_mellin_upper (s : ℂ) (hs : -1<s.re) (hi : 0<s.im) :
    planeFermiLogMellin s=Complex.Gamma s*planeFermiScalarBracket s := by
  let D := {z : ℂ | -1<z.re}∩{z : ℂ | 0<z.im}
  have hDopen : IsOpen D := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hDconn : IsPreconnected D :=
    ((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hLeft : AnalyticOnNhd ℂ planeFermiLogMellin D :=
    fun z hz=>plane_fermi_log_mellin_analytic hz.1
  let H (z : ℂ) := Complex.Gamma z*planeFermiScalarBracket z
  have hDiff : DifferentiableOn ℂ H D := by
    intro z hz
    have hZ₁ : z≠1 := fun h=>by simpa only [h,Complex.one_im,lt_self_iff_false] using (show 0<z.im from hz.2)
    have hZ₂ : z≠2 := by
      intro h
      have hi : 0<z.im := hz.2
      rw [h] at hi
      norm_num at hi
    have hΓ : ∀ n : ℕ, z≠-(n:ℂ) := fun n h=>by
      simpa only [h,Complex.neg_im,Complex.natCast_im,neg_zero,lt_self_iff_false] using (show 0<z.im from hz.2)
    exact ((Complex.differentiableAt_Gamma z hΓ).mul
      (plane_fermi_scalar_bracket_differentiable hZ₁ hZ₂)).differentiableWithinAt
  have hV : IsOpen {z : ℂ | 2<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hz : (3:ℂ)+Complex.I∈D := by norm_num [D,Complex.add_re,Complex.add_im]
  have hzV : (3:ℂ)+Complex.I∈{z : ℂ | 2<z.re} := by norm_num [Complex.add_re]
  have he : planeFermiLogMellin=ᶠ[𝓝 ((3:ℂ)+Complex.I)] H := by
    filter_upwards [hV.mem_nhds hzV] with z hz'
    exact plane_fermi_log_mellin_high z hz'
  exact hLeft.eqOn_of_preconnected_of_eventuallyEq (hDiff.analyticOnNhd hDopen) hDconn hz he ⟨hs,hi⟩

private theorem plane_fermi_log_mellin_zero :
    planeFermiLogMellin (0:ℂ)=deriv planeFermiScalarBracket (0:ℂ) := by
  let z (t : ℝ) := (t:ℂ)*Complex.I
  let l := 𝓝[Ioi (0:ℝ)] (0:ℝ)
  have hz : Tendsto z l (𝓝 (0:ℂ)) := by
    have hC : Continuous z := by unfold z; fun_prop
    have he : z 0=0 := by simp [z]
    rw [←he]
    exact hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ t : ℝ in l, 0<t :=
    self_mem_nhdsWithin
  have hz' : Tendsto z l (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hz,?_⟩
    filter_upwards [hPos] with t ht
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero
  have hL := (plane_fermi_log_mellin_analytic (s:=0) (by norm_num)).continuousAt.tendsto.comp hz
  have hG : Tendsto (fun t=>Complex.Gamma (z t+1)) l (𝓝 (1:ℂ)) := by
    have hΓ : ∀ n : ℕ, (1:ℂ)≠-(n:ℂ) := by
      intro n h
      have he := congrArg Complex.re h
      simp only [Complex.one_re,Complex.neg_re,Complex.natCast_re] at he
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    have he := (Complex.differentiableAt_Gamma 1 hΓ).continuousAt.tendsto
    rw [Complex.Gamma_one] at he
    exact he.comp (by simpa only [zero_add] using hz.add_const (1:ℂ))
  have hDer := (plane_fermi_scalar_bracket_differentiable (s:=0) (by norm_num) (by norm_num)).hasDerivAt
  have hS : Tendsto (fun s : ℂ=>planeFermiScalarBracket s/s) (𝓝[≠] (0:ℂ))
      (𝓝 (deriv planeFermiScalarBracket (0:ℂ))) := by
    rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field] at hDer
    simpa only [sub_zero,plane_fermi_scalar_bracket_zero] using hDer
  have hR := hG.mul (hS.comp hz')
  rw [one_mul] at hR
  have hAgree : (fun t=>Complex.Gamma (z t+1)*(planeFermiScalarBracket (z t)/z t))=ᶠ[l]
      (fun t=>planeFermiLogMellin (z t)) := by
    filter_upwards [hPos] with t ht
    have hI : 0<(z t).im := by simpa [z,Complex.mul_im] using ht
    have hRe : -1<(z t).re := by simp [z,Complex.mul_re]
    have hn : z t≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero
    rw [plane_fermi_log_mellin_upper (z t) hRe hI,Complex.Gamma_add_one (z t) hn]
    field_simp
  exact tendsto_nhds_unique hL (hR.congr' hAgree)

/-- The exact classical scalar evaluation left in the plane determinant. -/
theorem plane_fermi_logarithmic_integral_closed_form :
    (∫ r in Ioi (0:ℝ), log (1/4+r^2)*planeFermiWeight r) =
      (3+log 4)/16 - (deriv riemannZeta (-1:ℂ)).re - log (2*Real.pi)/4 := by
  have hE : planeFermiLogMellin (0:ℂ)=
      Complex.ofReal (∫ u in Ioi (0:ℝ), planeFermiLogKernel u/u) := by
    unfold planeFermiLogMellin
    rw [←integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp only
    rw [zero_sub,Complex.cpow_neg,Complex.cpow_one,Complex.ofReal_div,div_eq_mul_inv,mul_comm]
  have h := congrArg Complex.re (hE.symm.trans plane_fermi_log_mellin_zero)
  rw [Complex.ofReal_re,plane_fermi_scalar_bracket_derivative] at h
  rw [plane_fermi_logarithmic_integral_eq,h]
  ring

/-- The literal plane continuation and its closed-form determinant
density, stated with exactly the existing original domain and normalizations. -/
theorem hyperbolic_plane_mellin_density_proved :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ (0 : ℂ)∈U ∧ (1 : ℂ)∉U ∧
      {w : ℂ | 1<w.re}⊆U ∧ ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ U ∧
        (∀ w : ℂ, 1<w.re →
          ζ w=(Complex.Gamma w)⁻¹ *
            ∫ t in Ioi (0 : ℝ), (t : ℂ)^(w-1)*hyperbolicPlaneHeatDensity t) ∧
        -(deriv ζ (0 : ℂ)).re=hyperbolicPlaneDeterminantDensity :=
  plane_mellin_density_iff_log_fermi_integral.mpr plane_fermi_logarithmic_integral_closed_form

end WP.V5.Stage1.RegularizedHeat
