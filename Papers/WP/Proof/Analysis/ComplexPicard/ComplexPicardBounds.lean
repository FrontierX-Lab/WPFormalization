import Papers.WP.Proof.Analysis.ComplexPicard.ComplexPicardIteration
import Mathlib.Topology.MetricSpace.Lipschitz

noncomputable section
namespace WP.Analysis.ComplexPicard
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem approximation_mem_closedBall (F : ℂ × E → E) (hF : Differentiable ℂ F)
    (z₀ : ℂ) (w₀ : E) {r R M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hMR : r * M ≤ R)
    (hbound : ∀ z ∈ Metric.closedBall z₀ r, ∀ w ∈ Metric.closedBall w₀ R, ‖F (z, w)‖ ≤ M)
    (n : ℕ) : ∀ z ∈ Metric.closedBall z₀ r,
      approximation F hF z₀ w₀ n z ∈ Metric.closedBall w₀ R := by
  have hR : 0 ≤ R := (mul_nonneg hr.le hM).trans hMR
  induction n with
  | zero => intro z hz; simpa using (Metric.mem_closedBall_self (x := w₀) hR)
  | succ n ih =>
    intro z hz
    have hd : ∀ x ∈ Metric.closedBall z₀ r,
        ‖deriv (approximation F hF z₀ w₀ (n + 1)) x‖ ≤ M := by
      intro x hx
      rw [(approximation_succ_hasDerivAt F hF z₀ w₀ n x).deriv]
      exact hbound x hx _ (ih x hx)
    have h := (convex_closedBall z₀ r).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => approximation_entire F hF z₀ w₀ (n + 1) x) hd
      (Metric.mem_closedBall_self hr.le) hz
    simp only [approximation_initial] at h
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      _ ≤ M * ‖z - z₀‖ := h
      _ ≤ M * r := mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz) hM
      _ ≤ R := by nlinarith [hMR]

theorem approximation_first_bound (F : ℂ × E → E) (hF : Differentiable ℂ F)
    (z₀ : ℂ) (w₀ : E) {r R M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hMR : r * M ≤ R)
    (hbound : ∀ z ∈ Metric.closedBall z₀ r, ∀ w ∈ Metric.closedBall w₀ R, ‖F (z, w)‖ ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall z₀ r) :
    ‖approximation F hF z₀ w₀ 1 z - w₀‖ ≤ r * M := by
  have hR : 0 ≤ R := (mul_nonneg hr.le hM).trans hMR
  have hd : ∀ x ∈ Metric.closedBall z₀ r, ‖deriv (approximation F hF z₀ w₀ 1) x‖ ≤ M := by
    intro x hx
    rw [(approximation_succ_hasDerivAt F hF z₀ w₀ 0 x).deriv, approximation_zero]
    exact hbound x hx _ (Metric.mem_closedBall_self hR)
  have h := (convex_closedBall z₀ r).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => approximation_entire F hF z₀ w₀ 1 x) hd (Metric.mem_closedBall_self hr.le) hz
  simp only [approximation_initial] at h
  calc
    _ ≤ M * ‖z - z₀‖ := h
    _ ≤ M * r := mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz) hM
    _ = r * M := mul_comm _ _

/-- Uniform geometric increment bound for the actual entire Picard iterates. -/
theorem approximation_increment_bound (F : ℂ × E → E) (hF : Differentiable ℂ F)
    (z₀ : ℂ) (w₀ : E) {r R M : ℝ} {K : ℝ≥0}
    (hr : 0 < r) (hM : 0 ≤ M) (hMR : r * M ≤ R)
    (hbound : ∀ z ∈ Metric.closedBall z₀ r, ∀ w ∈ Metric.closedBall w₀ R, ‖F (z, w)‖ ≤ M)
    (hLip : ∀ z ∈ Metric.closedBall z₀ r, LipschitzOnWith K (fun w => F (z, w)) (Metric.closedBall w₀ R))
    (n : ℕ) : ∀ z ∈ Metric.closedBall z₀ r,
      ‖approximation F hF z₀ w₀ (n + 1) z - approximation F hF z₀ w₀ n z‖ ≤
        r * M * (r * K) ^ n := by
  have hmem := approximation_mem_closedBall F hF z₀ w₀ hr hM hMR hbound
  induction n with
  | zero => intro z hz; simpa using approximation_first_bound F hF z₀ w₀ hr hM hMR hbound hz
  | succ n ih =>
    let d : ℂ → E := fun z => approximation F hF z₀ w₀ (n + 2) z - approximation F hF z₀ w₀ (n + 1) z
    have hd : ∀ z, HasDerivAt d
        (F (z, approximation F hF z₀ w₀ (n + 1) z) - F (z, approximation F hF z₀ w₀ n z)) z := by
      intro z
      exact (approximation_succ_hasDerivAt F hF z₀ w₀ (n + 1) z).sub
        (approximation_succ_hasDerivAt F hF z₀ w₀ n z)
    have hb : ∀ z ∈ Metric.closedBall z₀ r, ‖deriv d z‖ ≤ K * (r * M * (r * K) ^ n) := by
      intro z hz
      rw [(hd z).deriv]
      have h := (hLip z hz).dist_le_mul
        _ (hmem (n + 1) z hz) _ (hmem n z hz)
      simp only [dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left (ih z hz) K.coe_nonneg)
    intro z hz
    have h := (convex_closedBall z₀ r).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hd x).differentiableAt) hb (Metric.mem_closedBall_self hr.le) hz
    have hd₀ : d z₀ = 0 := by simp [d]
    rw [hd₀, sub_zero] at h
    calc
      _ ≤ K * (r * M * (r * K) ^ n) * ‖z - z₀‖ := h
      _ ≤ K * (r * M * (r * K) ^ n) * r := by
        apply mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz)
        positivity
      _ = r * M * (r * K) ^ (n + 1) := by ring

end WP.Analysis.ComplexPicard
