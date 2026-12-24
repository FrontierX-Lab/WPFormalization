import Papers.WP.Proof.Analysis.Taylor
import Mathlib.Analysis.Analytic.Order

noncomputable section
namespace WP.Analysis.V5
open Set Filter
open scoped Topology

lemma analytic_local_taylor_bound (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (N : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      AnalyticOnNhd ℂ f (Metric.closedBall 0 r) ∧
      ∀ z : ℂ, ‖z‖ ≤ r →
        ‖f z-∑ i ∈ Finset.range N, WP.coeff f i*z^i‖ ≤ C*‖z‖^N := by
  obtain ⟨G,hG,hEq⟩ := hf.exists_eventuallyEq_sum_add_pow_mul N
  have hGn : ∀ᶠ z : ℂ in 𝓝 0, ‖G z‖ < ‖G 0‖+1 :=
    hG.continuousAt.norm.tendsto.eventually (eventually_lt_nhds (by linarith))
  have hevent : ∀ᶠ z : ℂ in 𝓝 0,
      f z = (∑ i ∈ Finset.range N, WP.coeff f i*z^i)+z^N*G z ∧
      ‖G z‖ ≤ ‖G 0‖+1 ∧ AnalyticAt ℂ f z := by
    filter_upwards [hEq,hGn,hf.eventually_analyticAt] with z hz hzn hza
    refine ⟨?_,hzn.le,hza⟩
    rw [hz]
    simp only [smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    unfold WP.coeff
    ring
  obtain ⟨R,hR,hsmall⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨R/2,‖G 0‖+1,by positivity,by positivity,?_,?_⟩
  · intro z hz
    have hzN : ‖z‖ ≤ R/2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    exact (hsmall (by rw [dist_zero_right];linarith)).2.2
  · intro z hz
    have he := hsmall (y := z) (by rw [dist_zero_right];linarith)
    rw [he.1,add_sub_cancel_left,norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_left he.2.1 (pow_nonneg (norm_nonneg _) N)).trans_eq (by ring)

end WP.Analysis.V5
