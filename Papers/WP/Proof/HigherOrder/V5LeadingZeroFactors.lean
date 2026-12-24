import Papers.WP.Proof.Volumes.OriginSaddleMatching
import Papers.WP.Proof.Analysis.AnalyticFactors

/-! The two actual real cusp factors in the leading volume have their
prescribed continuous zero-index values. Removable analytic ratios of Psi
fix their limits before any asymptotic volume estimate is used. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter
open scoped Topology

lemma leading_zero_index_factors_continuous (h : ℝ) (hh : 0 < h) :
    ContinuousWithinAt (fun k : ℝ => if k = 0 then 1 else
      Real.rpow (k/(Real.exp 1*XR (densityY (2*k/h)))) k) (Ici 0) 0 ∧
    ContinuousWithinAt (fun k : ℝ => if k = 0 then 1 else
      Real.sqrt (k/(h*euler Psi (XR (densityY (2*k/h)))))) (Ici 0) 0 := by
  let x : ℝ → ℝ := fun k => XR (densityY (2*k/h))
  have hx0 : x 0 = 0 := by simp [x, densityY_zero_parameter, XR_zero]
  have hν : Tendsto (fun k : ℝ => 2*k/h) (𝓝[≥] (0 : ℝ)) (𝓝[≥] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [mul_zero, zero_div] using
        (show ContinuousAt (fun k : ℝ => 2*k/h) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k hk
      exact div_nonneg (mul_nonneg (by norm_num) hk) hh.le
  have hxt : Tendsto x (𝓝[≥] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have ht := XR_continuous.continuousAt.tendsto.comp (Analysis.densityY_tendsto_zero_right.comp hν)
    simpa only [Function.comp_def, XR_zero] using ht
  have hΨ (k : ℝ) (hk : 0 ≤ k) : Psi (x k) = k/h := by
    have hd := Analysis.densityY_spec (2*k/h) (by positivity)
    dsimp only [x]
    rw [Psi, Analysis.inverseY_eq_of_root _ _ hd.1.2.le rfl, hd.2]
    ring
  have hxne (k : ℝ) (hk : 0 ≤ k) (hkne : k ≠ 0) : x k ≠ 0 := by
    intro hz
    have he : k/h = 0 := by rw [←hΨ k hk, hz, Analysis.Psi_zero_value]
    exact hkne ((div_eq_zero_iff.mp he).resolve_right hh.ne')
  obtain ⟨R, hR, hR0, hRe⟩ := Analysis.analytic_removable_ratio_at_zero Psi (fun z : ℝ => z)
    Analysis.Psi_origin_analytic.1 analyticAt_id Analysis.Psi_zero_value rfl (by simp)
  have hRtwo : R 0 = 2 := by simpa [Analysis.Psi_deriv_zero_value] using hR0
  obtain ⟨S, hS, hS0, hSe⟩ := Analysis.analytic_removable_ratio_at_zero Psi (euler Psi)
    Analysis.Psi_origin_analytic.1 Analysis.Psi_origin_analytic.2.1 Analysis.Psi_zero_value
    (by simp only [euler, zero_mul]) (by
      rw [Analysis.euler_deriv_zero Analysis.Psi_origin_analytic.1, Analysis.Psi_deriv_zero_value]
      norm_num)
  have hSone : S 0 = 1 := by
    simpa [Analysis.euler_deriv_zero Analysis.Psi_origin_analytic.1, Analysis.Psi_deriv_zero_value] using hS0
  have hRc : ContinuousWithinAt (fun k => R (x k)) (Ici 0) 0 := by
    change Tendsto (fun k => R (x k)) (𝓝[≥] (0 : ℝ)) (𝓝 (R (x 0)))
    simpa only [hx0, Function.comp_def] using hR.continuousAt.tendsto.comp hxt
  have hSc : ContinuousWithinAt (fun k => S (x k)) (Ici 0) 0 := by
    change Tendsto (fun k => S (x k)) (𝓝[≥] (0 : ℝ)) (𝓝 (S (x 0)))
    simpa only [hx0, Function.comp_def] using hS.continuousAt.tendsto.comp hxt
  constructor
  · have hc : ContinuousWithinAt (fun k => Real.rpow ((h/Real.exp 1)*R (x k)) k) (Ici 0) 0 :=
      (continuousWithinAt_const.mul hRc).rpow continuousWithinAt_id
        (Or.inl (by
          change (h/Real.exp 1)*R (x 0) ≠ 0
          rw [hx0, hRtwo]
          positivity))
    apply hc.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hxt.eventually hRe] with k hk he
      by_cases hk0 : k = 0
      · subst k
        simp
      · rw [ite_eq_right hk0]
        have hxk := hxne k hk hk0
        have hu : (h/Real.exp 1)*R (x k) = k/(Real.exp 1*x k) := by
          rw [←he hxk, hΨ k hk]
          field_simp [hh.ne', (Real.exp_pos 1).ne', hxk]
        rw [hu]
    · simp
  · have hc : ContinuousWithinAt (fun k => Real.sqrt (S (x k))) (Ici 0) 0 := hSc.sqrt
    apply hc.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hxt.eventually hSe] with k hk he
      by_cases hk0 : k = 0
      · subst k
        simp [hx0, hSone]
      · rw [ite_eq_right hk0, ←he (hxne k hk hk0), hΨ k hk, div_div]
    · simp [hx0, hSone]

end WP.HigherOrder.V5
