import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.Mean
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.Tail
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCoefficientBase

/-! Equation (Q.4) on the same actual WP law, with the logarithmic cutoff
fixed before sampling. Markov's inequality yields the associated exclusion. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.EndpointWaists
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open scoped BigOperators ENNReal Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)

include T MI in
/-- The original (Q.4) infinite sum bounds the actual expected count.
Its prefactor and exponential use the exact radii and (Q.2) cutoffs. -/
theorem original_q_long_waist_estimate (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (C₁ c : ℝ) (hC₁ : 8 ≤ C₁) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      let majorant := fun i =>
        let K := qWaistCutoff (gs i) (ns i) C₁
        let u := qWaistRatio (gs i) (ns i) C₁ c
        C * ((ns i : ℝ) * u ^ 2 * qLongWaistTail P (primitiveSaddleX (gs i) (ns i)) K u)
      Tendsto majorant atTop (𝓝 0) ∧
        ∀ᶠ i in atTop,
          (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
            (qLongWaistCount H X (qWaistCutoff (gs i) (ns i) C₁)
              (qWaistRatio (gs i) (ns i) C₁ c) : ℝ)
              ∂wpProbability G (gs i) (ns i)) ≤ majorant i := by
  obtain ⟨A, C, _, hC, hbound⟩ := qLongWaistCount_mean_bound H T MI
  obtain ⟨N, hN⟩ := exists_nat_gt A
  refine ⟨C, hC, ?_, ?_⟩
  · simpa only [mul_zero] using
      (qLongWaistInfiniteTail_tendsto_zero P gs ns hg hn C₁ c hC₁ hc).const_mul C
  · filter_upwards [hg.eventually_ge_atTop (N + 2), hn.eventually_ge_atTop (N + 2),
      qWaistRatio_eventually_small gs ns hg hn C₁ c hC₁ hc] with i hgi hni htilt
    have hgi2 : 2 ≤ gs i := by omega
    have hni2 : 2 ≤ ns i := by omega
    have hgR : (N : ℝ) + 2 ≤ gs i := by exact_mod_cast hgi
    have hnR : (N : ℝ) ≤ ((ns i - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show N ≤ ns i - 1 by omega)
    have hs : A ≤ min (2 * (gs i : ℝ) - 1) ((ns i - 1 : ℕ) : ℝ) :=
      le_min (by linarith) (hN.le.trans hnR)
    have hx := (WP.V5.DenseCapCount.dense_parameters_positive P (gs i) (ns i)
      (by omega) hni2).1
    refine (hbound (gs i) (ns i) hgi2 hni2 hs _ _ htilt.1).trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (qLongWaistTypes_sum_le_tail P hx htilt.2 _) (by positivity))
      hC.le

include T MI in
theorem qLongWaistCount_mean_tendsto_zero (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (C₁ c : ℝ) (hC₁ : 8 ≤ C₁) (hc : 0 < c) :
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      (qLongWaistCount H X (qWaistCutoff (gs i) (ns i) C₁)
        (qWaistRatio (gs i) (ns i) C₁ c) : ℝ)
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨_, _, hlim, hbound⟩ := original_q_long_waist_estimate H T MI
    gs ns hg hn C₁ c hC₁ hc
  exact squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => Nat.cast_nonneg _)))
    hbound hlim

include T MI in
/-- The probability of the actual measurable long-waist event tends to
zero, for the same surfaces and cutoffs as the first-moment estimate. -/
theorem qLongWaistEvent_probability_tendsto_zero (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (C₁ c : ℝ) (hC₁ : 8 ≤ C₁) (hc : 0 < c) :
    Tendsto (fun i => wpProbability G (gs i) (ns i)
      (qLongWaistEvent H (gs i) (ns i) (qWaistCutoff (gs i) (ns i) C₁)
        (qWaistRatio (gs i) (ns i) C₁ c))) atTop (𝓝 0) := by
  have hmean := qLongWaistCount_mean_tendsto_zero H T MI gs ns hg hn C₁ c hC₁ hc
  have hupper := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmean
  simp only [ENNReal.ofReal_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall (fun _ => zero_le))
  filter_upwards [hg.eventually_ge_atTop 2] with i hgi
  exact qLongWaistEvent_probability_le_mean H T MI hgi _ _

end WP.V5.EndpointWaists
