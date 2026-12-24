import Papers.WP.Proof.Spectral.Huang.ModelCauchy.Pointwise
import Papers.WP.Proof.Spectral.Funnel.ZetaIntegralSplit.Complete
import Papers.WP.Proof.Spectral.Hecke.Profile.HeckeScalarBasics

/-! SAME actual exponent, actual energy and exact model integral from the
already proved A=M+H split. Only the original approved Soares input occurs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ModelCauchy
open MeasureTheory Set Complex Filter CriticalCountProof ShiftedFourier ModelZeta ZetaSplit
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology

lemma actual_model_exponent_mem (s : ℝ) : modelExponent s ∈ Icc (1/2 : ℝ) 1 := by
  have hw : 2 ≤ 2*Real.cosh (s/4) := by nlinarith [Real.one_le_cosh (s/4)]
  by_cases he : 2*Real.cosh (s/4)=2
  · simp only [modelExponent, he, hecke_exponent_estimates.1]
    constructor <;> norm_num
  · have hh := hecke_exponent_estimates.2.2.2.1 _ (lt_of_le_of_ne hw (Ne.symm he))
    exact ⟨hh.1.le, hh.2.le⟩

lemma actual_model_exponent_continuous : Continuous modelExponent := by
  apply WP.V5.Spectral.HeckeProfileProof.heckeExponent_continuousOn.comp_continuous
    (show Continuous (fun s : ℝ => 2*Real.cosh (s/4)) by fun_prop)
  intro s
  change 2 ≤ 2*Real.cosh (s/4)
  nlinarith [Real.one_le_cosh (s/4)]

lemma actual_model_poles_ne (sigma r s : ℝ) (hs : 1 < sigma) :
    ((sigma : ℂ)-Complex.I*(r : ℂ) ≠ (modelExponent s : ℂ)) ∧
    ((sigma : ℂ)-Complex.I*(r : ℂ) ≠ 1-(modelExponent s : ℂ)) := by
  have hd := actual_model_exponent_mem s
  constructor <;> intro he <;> have hh := congrArg Complex.re he
  · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero] at hh
    linarith [hd.2]
  · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.one_re] at hh
    linarith [hd.1]

lemma actual_model_integrand_two_pole (sigma r s : ℝ) (hs : 1 < sigma) :
    modelIntegrand ((sigma : ℂ)-Complex.I*(r : ℂ)) s =
      (FunnelLaplace.waistWeight s : ℂ)*
        twoPole (modelExponent s) ((sigma : ℂ)-Complex.I*(r : ℂ)) := by
  obtain ⟨h1,h2⟩ := actual_model_poles_ne sigma r s hs
  unfold modelIntegrand
  rw [spectral_resolvent_poles s _ h1 h2]
  simp only [twoPole, one_div]

lemma actual_two_pole_joint_continuous (sigma : ℝ) (hs : 1 < sigma) :
    Continuous (fun p : ℝ × ℝ => twoPole (modelExponent p.2)
      ((sigma : ℂ)-Complex.I*(p.1 : ℂ))) := by
  have hδ : Continuous (fun p : ℝ × ℝ => (modelExponent p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (actual_model_exponent_continuous.comp continuous_snd)
  have hline : Continuous (fun p : ℝ × ℝ => (sigma : ℂ)-Complex.I*(p.1 : ℂ)) := by fun_prop
  have h1 := (hline.sub hδ).inv₀ (fun p => sub_ne_zero.mpr (actual_model_poles_ne sigma p.1 p.2 hs).1)
  have h2 := (hline.sub (continuous_const.sub hδ)).inv₀
    (fun p => sub_ne_zero.mpr (actual_model_poles_ne sigma p.1 p.2 hs).2)
  simpa only [twoPole, Pi.add_apply, Pi.inv_apply, Pi.sub_apply] using h1.fun_add h2

end WP.V5.Spectral.ModelCauchy
