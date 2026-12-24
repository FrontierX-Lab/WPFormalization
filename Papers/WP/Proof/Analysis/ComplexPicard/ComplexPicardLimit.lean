import Papers.WP.Proof.Analysis.ComplexPicard.ComplexPicardBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace WP.Analysis.ComplexPicard
open Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def increment (F : ℂ × E → E) (hF : Differentiable ℂ F) (z₀ : ℂ) (w₀ : E)
    (n : ℕ) (z : ℂ) : E :=
  approximation F hF z₀ w₀ (n + 1) z - approximation F hF z₀ w₀ n z

theorem sum_increment (F : ℂ × E → E) (hF : Differentiable ℂ F) (z₀ : ℂ) (w₀ : E)
    (n : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range n, increment F hF z₀ w₀ k z = approximation F hF z₀ w₀ n z - w₀ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; unfold increment; abel

/-- The actual Picard limit, constructed as the sum of the increments. -/
def solution (F : ℂ × E → E) (hF : Differentiable ℂ F) (z₀ : ℂ) (w₀ : E) (z : ℂ) : E :=
  w₀ + ∑' n, increment F hF z₀ w₀ n z

@[simp] theorem solution_initial (F : ℂ × E → E) (hF : Differentiable ℂ F)
    (z₀ : ℂ) (w₀ : E) : solution F hF z₀ w₀ z₀ = w₀ := by
  simp [solution, increment]

theorem approximation_tendstoUniformlyOn (F : ℂ × E → E) (hF : Differentiable ℂ F)
    (z₀ : ℂ) (w₀ : E) {r R M : ℝ} {K : ℝ≥0}
    (hr : 0 < r) (hM : 0 ≤ M) (hMR : r * M ≤ R) (hKr : r * K < 1)
    (hbound : ∀ z ∈ Metric.closedBall z₀ r, ∀ w ∈ Metric.closedBall w₀ R, ‖F (z, w)‖ ≤ M)
    (hLip : ∀ z ∈ Metric.closedBall z₀ r, LipschitzOnWith K (fun w => F (z, w)) (Metric.closedBall w₀ R)) :
    TendstoUniformlyOn (approximation F hF z₀ w₀) (solution F hF z₀ w₀) atTop
      (Metric.closedBall z₀ r) := by
  have hs : Summable (fun n : ℕ => r * M * (r * K) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hKr).mul_left (r * M)
  have hlim := tendstoUniformlyOn_tsum_nat hs
    (approximation_increment_bound F hF z₀ w₀ hr hM hMR hbound hLip)
  have hconst : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℂ => w₀) (fun _ => w₀)
      atTop (Metric.closedBall z₀ r) := tendsto_const_nhds.tendstoUniformlyOn_const _
  apply (hconst.add hlim).congr
  exact Eventually.of_forall fun n z _ => by
    change w₀ + ∑ k ∈ Finset.range n, increment F hF z₀ w₀ k z = _
    rw [sum_increment]
    abel

theorem solution_mem_closedBall (F : ℂ × E → E) (hF : Differentiable ℂ F)
    (z₀ : ℂ) (w₀ : E) {r R M : ℝ} {K : ℝ≥0}
    (hr : 0 < r) (hM : 0 ≤ M) (hMR : r * M ≤ R) (hKr : r * K < 1)
    (hbound : ∀ z ∈ Metric.closedBall z₀ r, ∀ w ∈ Metric.closedBall w₀ R, ‖F (z, w)‖ ≤ M)
    (hLip : ∀ z ∈ Metric.closedBall z₀ r, LipschitzOnWith K (fun w => F (z, w)) (Metric.closedBall w₀ R))
    {z : ℂ} (hz : z ∈ Metric.closedBall z₀ r) :
    solution F hF z₀ w₀ z ∈ Metric.closedBall w₀ R := by
  apply Metric.isClosed_closedBall.mem_of_tendsto
    ((approximation_tendstoUniformlyOn F hF z₀ w₀ hr hM hMR hKr hbound hLip).tendsto_at hz)
  exact Eventually.of_forall fun n => approximation_mem_closedBall F hF z₀ w₀ hr hM hMR hbound n z hz

theorem solution_analytic (F : ℂ × E → E) (hF : Differentiable ℂ F)
    (z₀ : ℂ) (w₀ : E) {r R M : ℝ} {K : ℝ≥0}
    (hr : 0 < r) (hM : 0 ≤ M) (hMR : r * M ≤ R) (hKr : r * K < 1)
    (hbound : ∀ z ∈ Metric.closedBall z₀ r, ∀ w ∈ Metric.closedBall w₀ R, ‖F (z, w)‖ ≤ M)
    (hLip : ∀ z ∈ Metric.closedBall z₀ r, LipschitzOnWith K (fun w => F (z, w)) (Metric.closedBall w₀ R)) :
    AnalyticOnNhd ℂ (solution F hF z₀ w₀) (Metric.ball z₀ r) := by
  have hlim := ((approximation_tendstoUniformlyOn F hF z₀ w₀ hr hM hMR hKr hbound hLip).mono
    Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
  have he : ∀ᶠ n in atTop, DifferentiableOn ℂ (approximation F hF z₀ w₀ n) (Metric.ball z₀ r) :=
    Eventually.of_forall fun n => (approximation_entire F hF z₀ w₀ n).differentiableOn
  exact (hlim.differentiableOn he Metric.isOpen_ball).analyticOnNhd Metric.isOpen_ball

theorem solution_hasDerivAt (F : ℂ × E → E) (hF : Differentiable ℂ F)
    (z₀ : ℂ) (w₀ : E) {r R M : ℝ} {K : ℝ≥0}
    (hr : 0 < r) (hM : 0 ≤ M) (hMR : r * M ≤ R) (hKr : r * K < 1)
    (hbound : ∀ z ∈ Metric.closedBall z₀ r, ∀ w ∈ Metric.closedBall w₀ R, ‖F (z, w)‖ ≤ M)
    (hLip : ∀ z ∈ Metric.closedBall z₀ r, LipschitzOnWith K (fun w => F (z, w)) (Metric.closedBall w₀ R))
    {z : ℂ} (hz : z ∈ Metric.ball z₀ r) :
    HasDerivAt (solution F hF z₀ w₀) (F (z, solution F hF z₀ w₀ z)) z := by
  have hlim := ((approximation_tendstoUniformlyOn F hF z₀ w₀ hr hM hMR hKr hbound hLip).mono
    Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
  have he : ∀ᶠ n in atTop, DifferentiableOn ℂ (approximation F hF z₀ w₀ n) (Metric.ball z₀ r) :=
    Eventually.of_forall fun n => (approximation_entire F hF z₀ w₀ n).differentiableOn
  have hdlim := ((hlim.deriv he Metric.isOpen_ball).tendsto_at hz).comp (tendsto_add_atTop_nat 1)
  have hp : Tendsto (fun n => (z, approximation F hF z₀ w₀ n z)) atTop
      (𝓝 (z, solution F hF z₀ w₀ z)) := by
    rw [nhds_prod_eq]
    exact tendsto_const_nhds.prodMk (hlim.tendsto_at hz)
  have hflim := (hF.continuous.continuousAt (x := (z, solution F hF z₀ w₀ z))).tendsto.comp hp
  have hdeq : deriv (solution F hF z₀ w₀) z = F (z, solution F hF z₀ w₀ z) := by
    apply tendsto_nhds_unique hdlim
    convert hflim using 1
    funext n
    exact (approximation_succ_hasDerivAt F hF z₀ w₀ n z).deriv
  rw [← hdeq]
  exact (solution_analytic F hF z₀ w₀ hr hM hMR hKr hbound hLip z hz).differentiableAt.hasDerivAt

end WP.Analysis.ComplexPicard
