import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneFermiSine
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! The literal logarithmic Fermi integral as a Laplace-cosine Mellin
kernel. Each interchange uses an integrable majorant. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory Real
open scoped _root_.Topology

private theorem integral_positive_exp {a : ℝ} (ha : 0<a) :
    IntegrableOn (fun u : ℝ=>Real.exp (-a*u)) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0

/-- The logarithm of the positive energy is recovered from the literal
damped cosine integral. No Fourier regularization is involved. -/
theorem positive_log_energy_laplace_cos (a r : ℝ) (ha : 0<a) (hr : 0≤r) :
    IntegrableOn (fun u : ℝ=>exp (-a*u)*(1-cos (u*r))/u) (Ioi 0) ∧
    log (a^2+r^2)-2*log a =
      2*∫ u in Ioi (0:ℝ), exp (-a*u)*(1-cos (u*r))/u := by
  let μ := (volume:Measure ℝ).restrict (Ioi 0)
  let ν := (volume:Measure ℝ).restrict (Ioc 0 r)
  let F (p : ℝ×ℝ) := exp (-a*p.1)*sin (p.1*p.2)
  have hI : Integrable F (μ.prod ν) := by
    have hE : Integrable (fun u : ℝ=>exp (-a*u)) μ := integral_positive_exp ha
    have hV : Integrable (fun _ : ℝ=>(1:ℝ)) ν := integrable_const _
    apply (hE.mul_prod hV).mono' (by unfold F; fun_prop)
    apply ae_of_all
    intro p
    simp only [F,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),mul_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have hLocal (u : ℝ) (hu : 0<u) :
      (∫ v, sin (u*v) ∂ν)=(1-cos (u*r))/u := by
    change (∫ v in Ioc (0:ℝ) r, sin (u*v))=_
    rw [←intervalIntegral.integral_of_le hr]
    have hD (v : ℝ) : HasDerivAt (fun v : ℝ=>-cos (u*v)/u) (sin (u*v)) v := by
      have h := ((((hasDerivAt_id v).const_mul u).cos).neg).div_const u
      convert h using 1
      · funext z
        rfl
      · simp only [id_eq]
        field_simp
    have hC : IntervalIntegrable (fun v : ℝ=>sin (u*v)) volume 0 r := by
      exact (by fun_prop : Continuous (fun v : ℝ=>sin (u*v))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _=>hD v) hC]
    rw [mul_zero,Real.cos_zero]
    ring
  have hE₁ (u : ℝ) (hu : 0<u) :
      (∫ v, F (u,v) ∂ν)=exp (-a*u)*(1-cos (u*r))/u := by
    dsimp only [F,Prod.fst,Prod.snd]
    rw [integral_const_mul,hLocal u hu]
    ring
  have hE₂ (v : ℝ) : (∫ u, F (u,v) ∂μ)=v/(a^2+v^2) := by
    dsimp only [F,Prod.fst,Prod.snd]
    simp_rw [mul_comm _ v]
    exact laplace_sine_integral a v ha
  have hEq : (fun u => ∫ v, F (u,v) ∂ν)=ᵐ[μ]
      (fun u => exp (-a*u)*(1-cos (u*r))/u) := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with u hu
    exact hE₁ u hu
  refine ⟨hI.integral_prod_left.congr hEq,?_⟩
  have hSwap :
      (∫ u in Ioi (0:ℝ), exp (-a*u)*(1-cos (u*r))/u) =
      ∫ v : ℝ in Ioc (0:ℝ) r, v/(a^2+v^2) := by
    calc
      _ = ∫ u, (∫ v, F (u,v) ∂ν) ∂μ := integral_congr_ae hEq.symm
      _ = ∫ v, (∫ u, F (u,v) ∂μ) ∂ν := integral_integral_swap (f:=fun u v=>F (u,v)) hI
      _ = _ := by simp_rw [hE₂]; rfl
  rw [hSwap,←intervalIntegral.integral_of_le hr]
  have hD (v : ℝ) : HasDerivAt (fun v : ℝ=>log (a^2+v^2)/2) (v/(a^2+v^2)) v := by
    have hZ : a^2+v^2≠0 := by positivity
    have h := (((hasDerivAt_pow 2 v).const_add (a^2)).log hZ).div_const 2
    convert h using 1
    norm_num
    ring
  have hV : IntervalIntegrable (fun v : ℝ=>v/(a^2+v^2)) volume 0 r := by
    have hC : Continuous (fun v : ℝ=>v/(a^2+v^2)) :=
      continuous_id.div (by fun_prop) (fun _=>by positivity)
    exact hC.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _=>hD v) hV]
  simp only [zero_pow two_ne_zero,add_zero,Real.log_pow,Nat.cast_ofNat]
  ring

private theorem one_sub_cos_le_abs (x : ℝ) : 1-cos x≤|x| := by
  let y := x/2
  have hSin : |sin y|≤1 := Real.abs_sin_le_one _
  have hSq : (sin y)^2≤|sin y| := by
    rw [←sq_abs (sin y),pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) hSin
  have he : 1-cos x=2*(sin y)^2 := by
    rw [show x=2*y by unfold y; ring,Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq y]
  calc
    _ = _ := he
    _ ≤ 2*|sin y| := by linarith
    _ ≤ 2*|y| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = _ := by unfold y; rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; ring

private theorem plane_fermi_r_weight_integrable :
    IntegrableOn (fun r : ℝ=>r*planeFermiWeight r) (Ioi 0) := by
  have h : IntegrableOn (fun r : ℝ=>r^2*exp (-(2*Real.pi)*r)) (Ioi 0) := by
    simpa only [Real.rpow_one,Real.rpow_two] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=2)
        (by norm_num) one_pos (by positivity : 0<2*Real.pi))
  refine h.mono' (by unfold planeFermiWeight; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with r hr
  have hr₀ : 0<r := hr
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr₀.le (plane_fermi_weight_nonneg hr₀.le))]
  calc
    _ ≤ r*(r*exp (-(2*Real.pi)*r)) :=
      mul_le_mul_of_nonneg_left (plane_fermi_weight_le hr₀.le) hr₀.le
    _ = _ := by ring

/-- Damped cosine kernel carrying the logarithmic hyperbolic-plane
remainder in its exact unshifted normalization. -/
def planeFermiLogKernel (u : ℝ) : ℝ :=
  2*exp (-u/2)*∫ r in Ioi (0:ℝ), (1-cos (u*r))*planeFermiWeight r

theorem plane_fermi_log_kernel_measurable : Measurable planeFermiLogKernel := by
  have h : StronglyMeasurable (Function.uncurry
      (fun u r : ℝ => (1-cos (u*r))*planeFermiWeight r)) := by
    unfold Function.uncurry planeFermiWeight
    fun_prop
  have ht := h.integral_prod_right (ν:=(volume:Measure ℝ).restrict (Ioi 0))
  unfold planeFermiLogKernel
  exact (by fun_prop : Measurable fun u : ℝ=>2*exp (-u/2)).mul ht.measurable

theorem plane_fermi_log_kernel_bound (u : ℝ) (hu : 0<u) :
    0≤planeFermiLogKernel u ∧
      planeFermiLogKernel u≤2*exp (-u/2)*u*
        (∫ r in Ioi (0:ℝ), r*planeFermiWeight r) := by
  let μ := (volume:Measure ℝ).restrict (Ioi 0)
  let g := fun r : ℝ=>(1-cos (u*r))*planeFermiWeight r
  have hL : ∀ᵐ r ∂μ, 0≤g r ∧ g r≤u*(r*planeFermiWeight r) := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with r hr
    have hr₀ : 0<r := hr
    have hN := plane_fermi_weight_nonneg hr₀.le
    have hBound := one_sub_cos_le_abs (u*r)
    rw [abs_of_nonneg (mul_nonneg hu.le hr₀.le)] at hBound
    exact ⟨mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) hN,
      (mul_le_mul_of_nonneg_right hBound hN).trans_eq (mul_assoc _ _ _)⟩
  have hG : Integrable g μ := by
    refine (plane_fermi_r_weight_integrable.const_mul u).mono' (by unfold g planeFermiWeight; fun_prop) ?_
    filter_upwards [hL] with r hr
    simpa only [Real.norm_eq_abs,abs_of_nonneg hr.1] using hr.2
  have h₀ : 0≤∫ r,g r ∂μ := integral_nonneg_of_ae (hL.mono (fun _ h=>h.1))
  have h₁ : (∫ r,g r ∂μ)≤∫ r,u*(r*planeFermiWeight r) ∂μ :=
    integral_mono_ae hG (plane_fermi_r_weight_integrable.const_mul u) (hL.mono (fun _ h=>h.2))
  unfold planeFermiLogKernel
  rw [integral_const_mul] at h₁
  exact ⟨mul_nonneg (by positivity) h₀,
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0≤2*exp (-u/2))).trans_eq (by ring)⟩

/-- The actual finite logarithmic Fermi integral is the zero Mellin
value of the damped cosine kernel plus the exact logarithmic constant. -/
theorem plane_fermi_logarithmic_integral_eq :
    (∫ r in Ioi (0:ℝ), log (1/4+r^2)*planeFermiWeight r) =
      log (1/2)/24 + ∫ u in Ioi (0:ℝ), planeFermiLogKernel u/u := by
  let μ := (volume:Measure ℝ).restrict (Ioi 0)
  let K (ur : ℝ×ℝ) := exp (-ur.1/2)*(1-cos (ur.1*ur.2))/ur.1 * planeFermiWeight ur.2
  have hE : IntegrableOn (fun u : ℝ=>exp (-u/2)) (Ioi 0) := by
    convert integral_positive_exp (a:=1/2) (by norm_num) using 1
    funext u
    congr 1
    ring
  have hKi : Integrable K (μ.prod μ) := by
    have hM : Measurable K := by
      unfold K
      exact (((by fun_prop : Measurable (fun ur : ℝ×ℝ=>exp (-ur.1/2)*(1-cos (ur.1*ur.2)))).div
        measurable_fst).mul (by unfold planeFermiWeight; fun_prop))
    refine (hE.mul_prod plane_fermi_r_weight_integrable).mono' hM.aestronglyMeasurable ?_
    have hn : ∀ᵐ ur : ℝ×ℝ ∂μ.prod μ, 0<ur.1 ∧ 0<ur.2 := by
      unfold μ
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    filter_upwards [hn] with ur h
    have hg : 0≤1-cos (ur.1*ur.2) := sub_nonneg.mpr (Real.cos_le_one _)
    have hBound := one_sub_cos_le_abs (ur.1*ur.2)
    rw [abs_of_nonneg (mul_nonneg h.1.le h.2.le)] at hBound
    unfold K
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity [h.1,h.2,hg,plane_fermi_weight_nonneg h.2.le])]
    have hDiv : (1-cos (ur.1*ur.2))/ur.1≤ur.2 :=
      (div_le_iff₀ h.1).mpr (by simpa only [mul_comm] using hBound)
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hDiv (Real.exp_pos (-ur.1/2)).le)
      (plane_fermi_weight_nonneg h.2.le)
    simpa only [div_eq_mul_inv,mul_assoc] using hh
  have hNear (r : ℝ) (hr : 0<r) :
      (∫ u, K (u,r) ∂μ) =
      ((log (1/4+r^2)-2*log (1/2))*planeFermiWeight r)/2 := by
    dsimp only [K,Prod.fst,Prod.snd]
    rw [integral_mul_const]
    have he := (positive_log_energy_laplace_cos (1/2) r (by norm_num) hr.le).2
    have he' : (log (1/4+r^2)-2*log (1/2)) =
        2*∫ u in Ioi (0:ℝ), exp (-u/2)*(1-cos (u*r))/u := by
      simpa only [show (1/2:ℝ)^2=1/4 by norm_num,show ∀ u : ℝ, -(1/2:ℝ)*u=-u/2 by intro u; ring] using he
    rw [he']
    ring
  have hFar (u : ℝ) :
      (∫ r, K (u,r) ∂μ)=planeFermiLogKernel u/u/2 := by
    dsimp only [K,Prod.fst,Prod.snd]
    unfold planeFermiLogKernel
    have hAssoc (r : ℝ) : exp (-u/2)*(1-cos (u*r))/u*planeFermiWeight r =
        (exp (-u/2)/u)*((1-cos (u*r))*planeFermiWeight r) := by ring
    simp_rw [hAssoc]
    rw [integral_const_mul]
    ring
  let f (r : ℝ) := log (1/4+r^2)*planeFermiWeight r
  let c := 2*log (1/2)
  let g (r : ℝ) := (f r-c*planeFermiWeight r)/2
  have hEq : (fun r=>∫ u, K (u,r) ∂μ)=ᵐ[μ] g := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with r hr
    rw [hNear r hr]
    dsimp [f,g,c]
    ring
  have hG : Integrable g μ := hKi.integral_prod_right.congr hEq
  have hF : Integrable f μ := by
    apply ((hG.const_mul 2).add (plane_fermi_weight_integrable.const_mul c)).congr
    apply ae_of_all
    intro r
    change 2*g r+c*planeFermiWeight r=f r
    unfold g
    ring
  have hS : (∫ r,g r ∂μ)=∫ u, planeFermiLogKernel u/u/2 ∂μ := by
    calc
      _ = ∫ r, (∫ u, K (u,r) ∂μ) ∂μ := integral_congr_ae hEq.symm
      _ = ∫ u, (∫ r, K (u,r) ∂μ) ∂μ :=
        (integral_integral_swap (f:=fun u r=>K (u,r)) hKi).symm
      _ = _ := by simp_rw [hFar]
  unfold g at hS
  rw [integral_div,integral_sub hF (plane_fermi_weight_integrable.const_mul c),integral_const_mul,
    integral_div] at hS
  change ((∫ r,f r ∂μ)-c*(∫ r in Ioi (0:ℝ),planeFermiWeight r))/2=
    (∫ u in Ioi (0:ℝ),planeFermiLogKernel u/u)/2 at hS
  rw [plane_fermi_first_moment] at hS
  unfold c at hS
  change (∫ r,f r ∂μ)=_
  linarith only [hS]

end WP.V5.Stage1.RegularizedHeat
