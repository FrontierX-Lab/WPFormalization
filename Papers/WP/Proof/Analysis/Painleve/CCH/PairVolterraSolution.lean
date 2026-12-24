import Papers.WP.Proof.Analysis.Painleve.CCH.PairVolterraFixedPoint

/-! Differential equations and the exact anchor of the constructed pair. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric Filter
open scoped Topology

lemma pairNextA_hasDerivAt {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {k F A B : ℂ → ℂ} (hk : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * ρ)))
    (hA : AnalyticOnNhd ℂ A (ball (0 : ℂ) ρ)) (qρ : ℂ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρ) :
    HasDerivAt (pairNextA ρ k F A B qρ) (pairAInput k A z) z := by
  have hzero : (0 : ℂ) ∈ ball (0 : ℂ) ρ := by simpa using hρ
  have hi := complexSegmentIntegral_hasDerivAt isOpen_ball
    ((convex_ball (0 : ℂ) ρ).starConvex hzero)
    (pairAInput_analyticOnNhd hρ hρ1 hk hA) hz
  convert (hi.const_add
    (qρ - pairNextB ρ k F A B ρ)).sub_const (complexSegmentIntegral (pairAInput k A) 0 ρ) using 1
  rfl

lemma pairNextB_euler {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {k F A B : ℂ → ℂ} (hk : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * ρ)))
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) ρ))
    (hAc : ContinuousOn A (closedBall (0 : ℂ) ρ)) (hBc : ContinuousOn B (closedBall (0 : ℂ) ρ))
    (hB : AnalyticOnNhd ℂ B (ball (0 : ℂ) ρ)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρ) :
    z * deriv (pairNextB ρ k F A B) z - (1 / 2 : ℂ) * pairNextB ρ k F A B z =
      pairBInput ρ k F A B z := by
  exact halfEulerInverse_equation isOpen_ball (convex_ball (0 : ℂ) ρ) (by simpa using hρ)
    (pairBInput_analyticOnNhd hρ hρ1 hk hF hAc hBc hB) hz

/-- The analytic pair and its equations are produced by the actual contraction. -/
theorem exists_analytic_pair_solution {ρ C : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hC : 1 ≤ C) (hsmall : 56 * ρ * C ≤ 1)
    (k F : ℂ → ℂ) (hk : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * ρ)))
    (hFc : ContinuousOn F (closedBall (0 : ℂ) ρ))
    (hFa : AnalyticOnNhd ℂ F (ball (0 : ℂ) ρ))
    (hb : ∀ z ∈ closedBall (0 : ℂ) (2 * ρ), ‖k z‖ ≤ C) (qρ : ℂ) :
    ∃ A B : ℂ → ℂ,
      ContinuousOn A (closedBall (0 : ℂ) ρ) ∧ ContinuousOn B (closedBall (0 : ℂ) ρ) ∧
      AnalyticOnNhd ℂ A (ball (0 : ℂ) ρ) ∧ AnalyticOnNhd ℂ B (ball (0 : ℂ) ρ) ∧
      A ρ + B ρ = qρ ∧
      (∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt A (pairAInput k A z) z) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, z * deriv B z - (1 / 2 : ℂ) * B z = pairBInput ρ k F A B z) := by
  obtain ⟨u, hu⟩ := exists_pairVolterra_fixedPoint hρ hρ1 hC hsmall k F hk hFc hFa hb qρ
  let A := extendValue u.1.val
  let B := extendValue u.2.val
  have hA : EqOn A (pairNextA ρ k F A B qρ) (closedBall (0 : ℂ) ρ) := by
    intro z hz
    have he := congrArg (fun v : DiskAlgebra ρ × DiskAlgebra ρ => v.1.val ⟨z, hz⟩) hu
    change extendValue u.1.val z = _
    rw [extendValue_coe u.1.val ⟨z, hz⟩]
    exact he.symm
  have hB : EqOn B (pairNextB ρ k F A B) (closedBall (0 : ℂ) ρ) := by
    intro z hz
    have he := congrArg (fun v : DiskAlgebra ρ × DiskAlgebra ρ => v.2.val ⟨z, hz⟩) hu
    change extendValue u.2.val z = _
    rw [extendValue_coe u.2.val ⟨z, hz⟩]
    exact he.symm
  refine ⟨A, B, u.1.continuousOn_extendValue, u.2.continuousOn_extendValue,
    u.1.analyticOnNhd_extendValue, u.2.analyticOnNhd_extendValue, ?_, ?_, ?_⟩
  · have hm : (ρ : ℂ) ∈ closedBall (0 : ℂ) ρ := by
      simpa only [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] using le_refl ρ
    rw [hA hm, hB hm]
    exact pairNext_anchor ρ k F A B qρ
  · intro z hz
    apply (pairNextA_hasDerivAt hρ hρ1 hk u.1.analyticOnNhd_extendValue qρ hz).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact hA (ball_subset_closedBall hw)
  · intro z hz
    have he : B =ᶠ[𝓝 z] pairNextB ρ k F A B := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hB (ball_subset_closedBall hw)
    rw [he.deriv_eq, hB (ball_subset_closedBall hz)]
    exact pairNextB_euler hρ hρ1 hk hFa u.1.continuousOn_extendValue
      u.2.continuousOn_extendValue u.2.analyticOnNhd_extendValue hz

end WP.Analysis.PainleveBorel
