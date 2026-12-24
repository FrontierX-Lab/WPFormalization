import Papers.WP.Proof.HigherOrder.V5CriticalUnitBigO
import Papers.WP.Proof.Volumes.PointMassCompact
import Papers.WP.Proof.Analysis.VarianceCompactLower
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter Asymptotics
open scoped Topology

lemma universalV_origin_quadratic_error (P : PsiTheory) :
    (fun x : ℝ => (universalV P x).re-1-x) =O[𝓝[>] (0:ℝ)] (fun x => x^2) := by
  have hV := PositiveConvolution.universalV_analytic_disk P (0:ℂ)
    (by simpa only [Metric.mem_ball,dist_zero_right,norm_zero] using Analysis.xCritical_pos_parameter)
  have hVr : AnalyticAt ℝ (universalV P) (0:ℂ) := hV.restrictScalars
  have hcomp : AnalyticAt ℝ (fun x : ℝ => universalV P (x:ℂ)) 0 :=
    hVr.comp (f := fun x : ℝ => (x:ℂ)) (Complex.ofRealCLM.analyticAt (0:ℝ))
  have ha : AnalyticAt ℝ (fun x : ℝ => (universalV P x).re) 0 :=
    (Complex.reCLM.analyticAt _).comp hcomp
  have hd := hV.differentiableAt.hasDerivAt.real_of_complex
  rw [PositiveConvolution.universalV_deriv_zero,Complex.one_re] at hd
  have ho := (Analysis.analytic_first_order_error_at_zero (fun x : ℝ => (universalV P x).re) ha).mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  simpa only [Complex.ofReal_zero,PositiveConvolution.universalV_zero,Complex.one_re,hd.deriv,one_mul] using ho

lemma coefficient_law_endpoint_scales_proved (P : PsiTheory) :
    (fun x : ℝ => (universalV P x).re-1-x) =O[𝓝[>] (0:ℝ)] (fun x => x^2) ∧
    (∀ j : ℕ, j ≤ 2 → (fun x : ℝ => ((euler^[j]) Psi) x-2*x)
      =O[𝓝[>] (0:ℝ)] (fun x => x^2)) ∧
    (fun x : ℝ => Psi x/(5/(4*(1-x/xCritical)))-1)
      =O[𝓝[<] xCritical] (fun x => Real.sqrt (1-x/xCritical)) ∧
    (fun x : ℝ => euler Psi x/(5/(4*(1-x/xCritical)^2))-1)
      =O[𝓝[<] xCritical] (fun x => Real.sqrt (1-x/xCritical)) ∧
    (fun x : ℝ => ((euler^[2]) Psi) x)
      =O[𝓝[<] xCritical] (fun x => (1-x/xCritical)⁻¹^3) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → b < xCritical →
      (∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc a b, |((euler^[m]) Psi) x| ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc a b, c ≤ euler Psi x)) := by
  obtain ⟨ε,hε,F₀,F₁,F₂,hF₀,hF₁,hF₂,hF₀0,hF₁0,htrace⟩ := Analysis.Psi_critical_analytic_factors
  refine ⟨universalV_origin_quadratic_error P,
    fun j hj => Analysis.Psi_origin_errors j (Finset.mem_range.mpr (by omega)),?_,?_,?_,?_⟩
  · have ho := critical_unit_relative_error Psi F₀ 1 ε (5/4) hε hF₀ hF₀0 (by norm_num)
      (fun t ht => by simpa only [Nat.reduceMul] using (htrace t ht).1)
    convert ho using 1
    funext x
    simp only [pow_one,div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  · have ho := critical_unit_relative_error (euler Psi) F₁ 2 ε (5/4) hε hF₁ hF₁0 (by norm_num)
      (fun t ht => by simpa only [Nat.reduceMul] using (htrace t ht).2.1)
    convert ho using 1
    funext x
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  · simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using
      critical_unit_power_bound (euler (euler Psi)) F₂ 3 ε hε hF₂
        (fun t ht => by simpa only [Nat.reduceMul] using (htrace t ht).2.2)
  · intro a b ha hab hbx
    refine ⟨?_,Analysis.compact_eulerPsi_positive_lower a b ha hab hbx⟩
    intro m
    have hEuler (x : ℝ) (hx : x ∈ Icc a b) : AnalyticAt ℝ ((euler^[m]) Psi) x := by
      induction m with
      | zero => exact Analysis.Psi_analyticAt_interior x ⟨ha.le.trans hx.1,hx.2.trans_lt hbx⟩
      | succ m ih =>
          rw [Function.iterate_succ_apply']
          change AnalyticAt ℝ (fun t : ℝ => t*deriv ((euler^[m]) Psi) t) x
          exact analyticAt_id.mul ih.deriv
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (fun x hx => (hEuler x hx).continuousAt.continuousWithinAt)
    exact ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun x hx => (hC x hx).trans (le_max_left _ _)⟩

end WP.HigherOrder.V5
