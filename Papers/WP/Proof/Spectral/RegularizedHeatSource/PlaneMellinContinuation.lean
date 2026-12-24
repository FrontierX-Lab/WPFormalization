import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneMellinRemainder
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.Prod

/-! The literal hyperbolic-plane Mellin continuation. The finite scalar
remainder determines its derivative without any additional spectral input. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory Real WP.Task2.CoefficientsWindows
open scoped _root_.Topology

/-- The canonical continuation of the plane term to all parameters away
from its simple leading pole at one. -/
def planeMellinContinuation (w : ℂ) : ℂ :=
  (1/(4*(Real.pi:ℂ)))*Complex.exp ((1-w)*(log (1/4:ℝ):ℂ))/(w-1)
    -(1/(Real.pi:ℂ))*planeFermiMellin w

theorem plane_mellin_continuation_differentiable {w : ℂ} (hw : w≠1) :
    AnalyticAt ℂ planeMellinContinuation w := by
  have h₁ : AnalyticAt ℂ (fun z : ℂ => (1/(4*(Real.pi:ℂ)))*
      Complex.exp ((1-z)*(log (1/4:ℝ):ℂ))) w :=
    analyticAt_const.mul (((analyticAt_const.sub analyticAt_id).mul analyticAt_const).cexp)
  exact (h₁.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw)).sub
    (analyticAt_const.mul (plane_fermi_mellin_entire w))

private theorem scaled_gamma_heat_integral {w : ℂ} (hw : 0<w.re) {a : ℝ} (ha : 0<a) :
    (∫ t : ℝ in Ioi 0, (t:ℂ)^(w-1)*Complex.exp (-(t:ℂ)*(a:ℂ))) =
      Complex.exp (-w*(log a:ℝ))*Complex.Gamma w := by
  let f (t : ℝ) := (t:ℂ)^(w-1)*Complex.exp (-t)
  let C := Complex.exp ((1-w)*(log a:ℝ))
  have hEq (t : ℝ) (ht : 0<t) :
      (t:ℂ)^(w-1)*Complex.exp (-(t:ℂ)*(a:ℂ))=C*f (a*t) := by
    unfold C f
    rw [Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg ha.le ht.le,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (w-1),
      ←Complex.ofReal_log ha.le]
    rw [show -((a:ℂ)*(t:ℂ))=-(t:ℂ)*(a:ℂ) by ring]
    have hCancel : Complex.exp ((1-w)*(log a:ℝ))*
        Complex.exp ((log a:ℝ)*(w-1))=1 := by
      rw [←Complex.exp_add,show (1-w)*(log a:ℝ)+(log a:ℝ)*(w-1)=0 by ring,Complex.exp_zero]
    calc
      _ = (Complex.exp ((1-w)*(log a:ℝ))*Complex.exp ((log a:ℝ)*(w-1)))*
          ((t:ℂ)^(w-1)*Complex.exp (-(t:ℂ)*(a:ℂ))) := by rw [hCancel,one_mul]
      _ = _ := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht=>hEq t ht),integral_const_mul]
  rw [show (∫ t : ℝ in Ioi 0, f (a*t))=a⁻¹ • (∫ t : ℝ in Ioi 0, f t) by
    simpa only [mul_zero] using integral_comp_mul_left_Ioi f 0 ha]
  have hΓ : (∫ t : ℝ in Ioi 0, f t)=Complex.GammaIntegral w := by
    simp only [f,Complex.GammaIntegral,Complex.ofReal_exp,Complex.ofReal_neg,mul_comm]
  rw [hΓ,←Complex.Gamma_eq_integral hw,Complex.real_smul,Complex.ofReal_inv,←mul_assoc]
  congr 1
  unfold C
  have ha' : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hInv : (a:ℂ)⁻¹=Complex.exp (-(log a:ℝ)) := by
    rw [←Complex.ofReal_neg,←Complex.ofReal_exp,Real.exp_neg,Real.exp_log ha,Complex.ofReal_inv]
  rw [hInv,←Complex.exp_add]
  congr 1
  ring

private theorem cpow_exp_linear_integrable {w : ℂ} (hw : 0<w.re) {a : ℝ} (ha : 0<a) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(w-1)*Complex.exp (-(t:ℂ)*(a:ℂ))) (Ioi 0) := by
  have h₁ : -1<w.re-1 := by linarith
  have h : IntegrableOn (fun t : ℝ => t^(w.re-1)*exp (-a*t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow h₁ one_pos ha
  refine h.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioi] with t ht
  have ht₀ : 0<t := ht
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht₀]
  simp [Complex.norm_exp,Complex.mul_re,mul_comm]

private theorem fermi_mellin_fubini {w : ℂ} (hw : 0<w.re) :
    let h := fun t r : ℝ => Complex.exp (-(t:ℂ)*((1/4+r^2:ℝ):ℂ))*(planeFermiWeight r:ℂ)
    IntegrableOn (fun t : ℝ => (t:ℂ)^(w-1)*(∫ r in Ioi (0:ℝ), h t r)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), (t:ℂ)^(w-1)*(∫ r in Ioi (0:ℝ), h t r)) =
      Complex.Gamma w*planeFermiMellin w := by
  dsimp only
  let μ := (volume:Measure ℝ).restrict (Ioi 0)
  let K (tr : ℝ×ℝ) := (tr.1:ℂ)^(w-1)*
    (Complex.exp (-(tr.1:ℂ)*((1/4+tr.2^2:ℝ):ℂ))*(planeFermiWeight tr.2:ℂ))
  have h₁ : -1<w.re-1 := by linarith
  have hG : IntegrableOn (fun t : ℝ => t^(w.re-1)*exp (-t/4)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (b:=1/4) (p:=1) h₁ one_pos (by norm_num)
    simpa only [Real.rpow_one,show -(1/4:ℝ)=-(1:ℝ)/4 by ring,div_mul_eq_mul_div,neg_mul,one_mul] using h
  have hB := hG.mul_prod plane_fermi_weight_integrable
  have hKi : Integrable K (μ.prod μ) := by
    refine hB.mono' (by unfold K planeFermiWeight; fun_prop) ?_
    have hP : ∀ᵐ tr : ℝ×ℝ ∂μ.prod μ, 0<tr.1 ∧ 0<tr.2 := by
      unfold μ
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    filter_upwards [hP] with tr htr
    obtain ⟨t,r⟩ := tr
    obtain ⟨ht,hr⟩ := htr
    unfold K
    simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.sub_re,Complex.one_re,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (plane_fermi_weight_nonneg hr.le),
      Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,neg_zero,mul_zero,sub_zero]
    change 0<t at ht
    change 0<r at hr
    rw [mul_assoc (t^(w.re-1))]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
    apply mul_le_mul_of_nonneg_right _ (plane_fermi_weight_nonneg hr.le)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sq_nonneg r) ht.le]
  have hLeft (t : ℝ) : (∫ r, K (t,r) ∂μ)=
      (t:ℂ)^(w-1)*(∫ r, Complex.exp (-(t:ℂ)*((1/4+r^2:ℝ):ℂ))*(planeFermiWeight r:ℂ) ∂μ) := by
    dsimp only [K,Prod.fst,Prod.snd]
    rw [integral_const_mul]
  have hRight (r : ℝ) : (∫ t, K (t,r) ∂μ)=
      Complex.Gamma w*(Complex.exp (-w*(log (1/4+r^2):ℝ))*(planeFermiWeight r:ℂ)) := by
    dsimp only [K,Prod.fst,Prod.snd]
    simp_rw [←mul_assoc ((_:ℂ)^(w-1))]
    rw [integral_mul_const,scaled_gamma_heat_integral hw (by positivity : 0<(1/4+r^2:ℝ))]
    ring
  have h := hKi.integral_prod_left
  have hFunction :
      (fun t : ℝ => ∫ r, K (t,r) ∂μ) =
      (fun t : ℝ => (t:ℂ)^(w-1)*(∫ r, Complex.exp (-(t:ℂ)*((1/4+r^2:ℝ):ℂ))*(planeFermiWeight r:ℂ) ∂μ)) :=
    funext hLeft
  rw [hFunction] at h
  refine ⟨h,?_⟩
  calc
    _ = ∫ t, (∫ r, K (t,r) ∂μ) ∂μ := integral_congr_ae (ae_of_all _ (fun t=>(hLeft t).symm))
    _ = ∫ r, (∫ t, K (t,r) ∂μ) ∂μ :=
      integral_integral_swap (f:=fun t r=>K (t,r)) hKi
    _ = _ := by
      simp_rw [hRight]
      rw [integral_const_mul]
      rfl

/-- Exact equality of the analytic continuation with the printed plane
Mellin integral throughout its original half-plane of convergence. -/
theorem plane_mellin_continuation_eq_integral (w : ℂ) (hw : 1<w.re) :
    planeMellinContinuation w = (Complex.Gamma w)⁻¹*
      ∫ t in Ioi (0:ℝ), (t:ℂ)^(w-1)*hyperbolicPlaneHeatDensity (t:ℂ) := by
  let h (t r : ℝ) := Complex.exp (-(t:ℂ)*((1/4+r^2:ℝ):ℂ))*(planeFermiWeight r:ℂ)
  let A := 1/(4*(Real.pi:ℂ))
  let B := 1/(Real.pi:ℂ)
  have hPow (t : ℝ) (ht : 0<t) : (t:ℂ)^(w-1)/(t:ℂ)=(t:ℂ)^((w-1)-1) := by
    rw [Complex.cpow_sub (w-1) 1 (Complex.ofReal_ne_zero.mpr ht.ne'),Complex.cpow_one]
  have hEh (t : ℝ) (ht : t∈Ioi (0:ℝ)) :
      (t:ℂ)^(w-1)*hyperbolicPlaneHeatDensity (t:ℂ) =
        A*((t:ℂ)^((w-1)-1)*Complex.exp (-(t:ℂ)*((1/4:ℝ):ℂ)))-
          B*((t:ℂ)^(w-1)*(∫ r in Ioi (0:ℝ), h t r)) := by
    rw [plane_heat_fermi_decomposition t ht,←hPow t ht,Complex.ofReal_div,Complex.ofReal_one]
    unfold h A B
    push_cast
    ring
  have hw' : 0<(w-1).re := by linarith [Complex.sub_re w 1,Complex.one_re]
  have hg := cpow_exp_linear_integrable hw' (by norm_num : (0:ℝ)<1/4)
  have hF := fermi_mellin_fubini (zero_lt_one.trans hw)
  dsimp only at hF
  rw [setIntegral_congr_fun measurableSet_Ioi hEh,
    integral_sub (hg.const_mul A) (hF.1.const_mul B),integral_const_mul,integral_const_mul,
    scaled_gamma_heat_integral hw' (by norm_num : (0:ℝ)<1/4),hF.2]
  have hw1 : w-1≠0 := by
    intro hz
    have hz' := congrArg Complex.re hz
    simp only [Complex.sub_re,Complex.one_re,Complex.zero_re] at hz'
    linarith
  have hΓ : Complex.Gamma w≠0 := Complex.Gamma_ne_zero_of_re_pos (zero_lt_one.trans hw)
  have he := Complex.Gamma_add_one (w-1) hw1
  rw [sub_add_cancel] at he
  have hΓ' : Complex.Gamma (w-1)≠0 :=
    fun hz=>hΓ (by simp only [he,hz,mul_zero])
  unfold planeMellinContinuation
  rw [show -(w-1)=1-w by ring,he]
  change A*Complex.exp _/(w-1)-B*planeFermiMellin w=_
  field_simp

/-- The derivative of the original plane term is reduced to a single
explicit convergent logarithmic integral at the exact unshifted energy. -/
theorem plane_mellin_continuation_derivative_integral :
    -(deriv planeMellinContinuation (0:ℂ)).re =
      (1+log 4)/(16*Real.pi) -
        (1/Real.pi)*∫ r in Ioi (0:ℝ), log (1/4+r^2)*planeFermiWeight r := by
  let a : ℝ := 1/4
  let c : ℝ := 1/(4*Real.pi)
  let b : ℝ := 1/Real.pi
  let l : ℂ := (log a:ℂ)
  let H (w : ℂ) := Complex.exp ((1-w)*l)
  have hE : H 0=(a:ℂ) := by
    unfold H l
    simp only [sub_zero,one_mul,←Complex.ofReal_exp,Real.exp_log (by positivity : 0<a)]
  have hArg : HasDerivAt (fun z : ℂ => (1-z)*l) (-l) 0 := by
    simpa only [Pi.sub_apply,id_eq,zero_sub,one_mul,neg_mul] using
      (((hasDerivAt_const (0:ℂ) (1:ℂ)).sub (hasDerivAt_id (0:ℂ))).mul_const l)
  have hH : HasDerivAt H ((a:ℂ)*(-l)) 0 := by
    simpa only [H,hE] using hArg.cexp
  have hD := (hH.const_mul (c:ℂ)).div
    ((hasDerivAt_id (0:ℂ)).sub_const 1) (by norm_num : (0:ℂ)-1≠0)
  let I : ℝ := ∫ r in Ioi (0:ℝ), -log (1/4+r^2)*planeFermiWeight r
  have hS : HasDerivAt (fun z : ℂ => (b:ℂ)*planeFermiMellin z) ((b:ℂ)*(I:ℂ)) 0 :=
    plane_fermi_mellin_deriv_zero.const_mul (b:ℂ)
  have hComb : HasDerivAt planeMellinContinuation
      ((c*a*(log a-1)-b*I:ℝ):ℂ) 0 := by
    have hd := hD.sub hS
    convert hd using 1
    · ext z
      simp [planeMellinContinuation,H,a,c,b,l]
    · simp [hE,l]
      ring
  rw [hComb.deriv,Complex.ofReal_re]
  have hI : I = -(∫ r in Ioi (0:ℝ), log (1/4+r^2)*planeFermiWeight r) := by
    unfold I
    simp only [neg_mul,integral_neg]
  have hLog : log a = - log 4 := by
    unfold a
    rw [one_div,Real.log_inv]
  rw [hI,hLog]
  unfold a b c
  ring

/-- Existence on the exact original half-plane and entire punctured
continuation of the hyperbolic-plane Mellin transform. -/
theorem plane_mellin_unconditional_continuation :
    let U : Set ℂ := {1}ᶜ
    IsOpen U ∧ IsPreconnected U ∧ (0:ℂ)∈U ∧ (1:ℂ)∉U ∧
      {w : ℂ | 1<w.re}⊆U ∧ DifferentiableOn ℂ planeMellinContinuation U ∧
      ∀ w : ℂ, 1<w.re → planeMellinContinuation w=(Complex.Gamma w)⁻¹*
        ∫ t in Ioi (0:ℝ), (t:ℂ)^(w-1)*hyperbolicPlaneHeatDensity (t:ℂ) := by
  dsimp only
  have hRank : 1<Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  refine ⟨isClosed_singleton.isOpen_compl,
    (isConnected_compl_singleton_of_one_lt_rank hRank (1:ℂ)).isPreconnected,
    by simp,by simp,?_,?_,plane_mellin_continuation_eq_integral⟩
  · intro w hw
    change 1<w.re at hw
    intro he
    rw [mem_singleton_iff.mp he,Complex.one_re] at hw
    exact (lt_irrefl _ hw)
  · intro w hw
    exact (plane_mellin_continuation_differentiable hw).differentiableAt.differentiableWithinAt

/-- The closed form of the plane normalization is exactly the remaining
scalar Fermi integral evaluation. The Mellin continuation is proved on
the original domain and is unique on every admitted connected domain. -/
theorem plane_mellin_density_iff_log_fermi_integral :
    (∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ (0:ℂ)∈U ∧ (1:ℂ)∉U ∧
      {w : ℂ | 1<w.re}⊆U ∧ ∃ ζ : ℂ→ℂ, DifferentiableOn ℂ ζ U ∧
        (∀ w : ℂ, 1<w.re →
          ζ w=(Complex.Gamma w)⁻¹*∫ t in Ioi (0:ℝ),
            (t:ℂ)^(w-1)*hyperbolicPlaneHeatDensity (t:ℂ)) ∧
        -(deriv ζ (0:ℂ)).re=hyperbolicPlaneDeterminantDensity) ↔
    (∫ r in Ioi (0:ℝ), log (1/4+r^2)*planeFermiWeight r) =
      (3+log 4)/16 - (deriv riemannZeta (-1:ℂ)).re - log (2*Real.pi)/4 := by
  let L := ∫ r in Ioi (0:ℝ), log (1/4+r^2)*planeFermiWeight r
  let D := (deriv riemannZeta (-1:ℂ)).re
  have hπ : Real.pi≠0 := Real.pi_pos.ne'
  have hScalar : -(deriv planeMellinContinuation (0:ℂ)).re=hyperbolicPlaneDeterminantDensity ↔
      L=(3+log 4)/16-D-log (2*Real.pi)/4 := by
    rw [plane_mellin_continuation_derivative_integral]
    change (1+log 4)/(16*Real.pi)-(1/Real.pi)*L =
        (4*D-1/2+log (2*Real.pi))/(4*Real.pi) ↔ _
    constructor
    · intro h
      field_simp at h
      rw [mul_comm Real.pi (2:ℝ)] at h
      linarith
    · intro h
      rw [h]
      field_simp
      ring
  constructor
  · rintro ⟨U,hU,hConn,h0,h1,hSub,ζ,hζ,hζEq,hDensity⟩
    have hAζ := hζ.analyticOnNhd hU
    have hAc : AnalyticOnNhd ℂ planeMellinContinuation U :=
      fun w hw=>plane_mellin_continuation_differentiable (fun hw1=>h1 (hw1 ▸ hw))
    let V := {w : ℂ | 1<w.re}
    have hV : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2:ℂ)∈V := by change 1<(2:ℂ).re; norm_num
    have hEv : ζ=ᶠ[𝓝 (2:ℂ)] planeMellinContinuation := by
      filter_upwards [hV.mem_nhds h2] with w hw
      exact (hζEq w hw).trans (plane_mellin_continuation_eq_integral w hw).symm
    have hEq := hAζ.eqOn_of_preconnected_of_eventuallyEq hAc hConn (hSub h2) hEv
    have hNe : ζ=ᶠ[𝓝 (0:ℂ)] planeMellinContinuation :=
      Filter.mem_of_superset (hU.mem_nhds h0) hEq
    rw [hNe.deriv_eq] at hDensity
    exact hScalar.mp hDensity
  · intro h
    obtain ⟨hU,hConn,h0,h1,hSub,hD,hI⟩ := plane_mellin_unconditional_continuation
    exact ⟨{1}ᶜ,hU,hConn,h0,h1,hSub,planeMellinContinuation,hD,hI,hScalar.mpr h⟩

end WP.V5.Stage1.RegularizedHeat
