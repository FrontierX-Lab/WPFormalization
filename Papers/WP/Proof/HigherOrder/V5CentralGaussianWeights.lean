import Papers.WP.Proof.Analysis.GaussianTaylorRemainder
noncomputable section
namespace WP.HigherOrder.V5
open WP.Analysis Set Filter MeasureTheory
open scoped Topology

lemma gaussian_real_polynomial_integrable (P:Polynomial ℝ) (a:ℝ) (ha:0 < a) :
    Integrable (fun t:ℝ=>P.eval t*Real.exp (-a*t^2)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    convert hP.add hQ using 1
    ext t
    simp only [Polynomial.eval_add,add_mul,Pi.add_apply]
  | monomial n c =>
    simpa only [Polynomial.eval_monomial,mul_assoc] using (gaussian_monomial_integrable a ha n).const_mul c

lemma central_gaussian_weight_integrable (a:ℝ) (ha:0 < a) :
    Integrable (fun t:ℝ=>Real.exp (-a*t^2)*(1+t^2)^16) := by
  have hp := gaussian_real_polynomial_integrable ((1+(Polynomial.X:Polynomial ℝ)^2)^16) a ha
  simpa only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,mul_comm] using hp

lemma central_gaussian_weight_nonneg (a t:ℝ) : 0 ≤ Real.exp (-a*t^2)*(1+t^2)^16 := by positivity

lemma central_gaussian_tail_integral_bound (f:ℝ→ℂ) (U T:ℝ) (hU:0 ≤ U) (hT:0 ≤ T)
    (hb:∀ t:ℝ, ‖f t‖ ≤ U*Real.exp (-(1/2:ℝ)*t^2)*(1+t^2)^16) :
    ‖∫ t:ℝ in (Icc (-T) T)ᶜ,f t‖ ≤
      U*Real.exp (-T^2/4)*(∫ t:ℝ,Real.exp (-(1/4:ℝ)*t^2)*(1+t^2)^16) := by
  let G:ℝ→ℝ := fun t=>Real.exp (-(1/4:ℝ)*t^2)*(1+t^2)^16
  have hG:Integrable G := central_gaussian_weight_integrable _ (by norm_num)
  have hpoint:∀ t∈(Icc (-T) T)ᶜ, ‖f t‖ ≤ (U*Real.exp (-T^2/4))*G t := by
    intro t ht
    have hab:T ≤ |t| := by
      by_contra hn
      have habs:|t| < T := lt_of_not_ge hn
      exact ht ⟨(abs_lt.mp habs).1.le,(abs_lt.mp habs).2.le⟩
    have hs:T^2 ≤ t^2 := by nlinarith [sq_abs t]
    have he:Real.exp (-(1/2:ℝ)*t^2) ≤ Real.exp (-T^2/4)*Real.exp (-(1/4:ℝ)*t^2) := by
      rw [←Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    apply (hb t).trans
    calc
      _ ≤ U*(Real.exp (-T^2/4)*Real.exp (-(1/4:ℝ)*t^2))*(1+t^2)^16 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hU) (by positivity)
      _ = (U*Real.exp (-T^2/4))*G t := by dsimp only [G];ring
  have hi:Integrable (fun t=>(U*Real.exp (-T^2/4))*G t) := hG.const_mul _
  have hnorm := norm_integral_le_of_norm_le hi.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Icc.compl hpoint)
  have hsum := setIntegral_le_integral (s:=(Icc (-T) T)ᶜ) hi (Eventually.of_forall (fun t=>by dsimp [G];positivity))
  apply (hnorm.trans hsum).trans_eq
  rw [integral_const_mul]
end WP.HigherOrder.V5
