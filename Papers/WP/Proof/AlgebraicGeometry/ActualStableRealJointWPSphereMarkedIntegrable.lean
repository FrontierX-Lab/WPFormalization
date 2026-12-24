import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedPoleMean

/-! Integrable singularities in a punctured complex disk. -/

noncomputable section
set_option autoImplicit false

open Set Filter Metric MeasureTheory
open scoped Topology Real
open WP.Analysis.PlanarRegularity.Beltrami

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere


variable {q : ℂ → ℂ} {r : ℝ}

theorem pole_of_small (hr : 0 < r)
    (ha : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → AnalyticAt ℂ q z)
    (hs : Tendsto (fun z : ℂ => ‖z‖ ^ 2 * ‖q z‖) (𝓝[≠] 0) (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ * ‖q z‖ ≤ C := by
  let f := fun z => z * q z
  have hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ f z := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds (0 : ℂ) hr)] with z hz hz'
    exact differentiableAt_id.mul (ha z hz' hz).differentiableAt
  have ht : Tendsto f (𝓝[≠] 0) (𝓝 ((𝓝[≠] 0).limUnder f)) := by
    apply Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_isLittleO hd
    apply (Asymptotics.isLittleO_iff_tendsto _).mpr
    · apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply hs.congr'
      filter_upwards with z
      simp only [f,zero_mul,sub_zero,div_inv_eq_mul,norm_mul]
      ring
    intro z hz
    simp only [sub_zero,inv_eq_zero] at hz
    rw [hz,sub_self]
  refine ⟨‖(𝓝[≠] 0).limUnder f‖ + 1,by positivity,?_⟩
  filter_upwards [ht.norm.eventually (gt_mem_nhds (lt_add_one _))] with z hz
  rw [← norm_mul]
  exact hz.le

theorem weighted_pole (hr : 0 < r)
    (ha : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → AnalyticAt ℂ q z)
    (hi : IntegrableOn (fun z : ℂ => ‖q z‖) (ball 0 r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ * ‖q z‖ ≤ C := by
  apply pole_of_small hr ha
  have ht := ((shrinking_integral hr hi).mono_left
    (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))).const_mul (4 / π)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (norm_nonneg _)) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0 : ℂ) (half_pos hr))] with z hn hz
  exact punctured_mean ha (mem_ball_zero_iff.mp hz) hn

theorem weighted_square_pole (hr : 0 < r)
    (ha : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → AnalyticAt ℂ q z)
    (hi : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2 * ‖q z‖ ^ 2) (ball 0 r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ * ‖q z‖ ≤ C := by
  let g := fun z => (z * q z) ^ 2
  have hg : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → AnalyticAt ℂ g z :=
    fun z hz hn => (analyticAt_id.mul (ha z hz hn)).pow _
  obtain ⟨C,hC,h⟩ := weighted_pole hr hg (by simpa only [g,norm_pow,norm_mul,mul_pow] using hi)
  apply pole_of_small hr ha
  have ht : Tendsto (fun z : ℂ => Real.sqrt (‖z‖ * C)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Function.comp_def,norm_zero,zero_mul,Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        (((continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mul_const C).mono_left
          (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (norm_nonneg _)) ?_
  filter_upwards [h] with z hz
  apply Real.le_sqrt_of_sq_le
  simp only [g,norm_pow,norm_mul] at hz
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hz (norm_nonneg _))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
