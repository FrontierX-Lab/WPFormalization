import Papers.WP.Proof.HigherOrder.V5ActualMarkedRealAnalytic
import Papers.WP.Proof.Analysis.V5ActualMarkedModelRealAnalytic
import Papers.WP.Proof.HigherOrder.V5FixedFiniteMarkedRelative

noncomputable section
namespace WP.HigherOrder.V5
open Set Filter
open scoped Topology

/-- The literal finite real model formula, definitionally equal to the existing
public finiteMarkedRealModel. This private math owner does not import that public theorem leaf. -/
def finiteMarkedModelValue (P : PsiTheory) (g p K : ℕ) (x : ℝ) : ℝ :=
  markedModel g p (inverseY x)/Real.pi*
    realFiniteMarkedFactor P p (complexity g p) K (inverseY x)

lemma finite_marked_real_model_analytic (P : PsiTheory) (g p K : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx : x ∈ Ico (0:ℝ) xCritical) : AnalyticAt ℝ (finiteMarkedModelValue P g p K) x := by
  have hY := (inverseY_branch x hx).1
  have hinv := WP.Analysis.inverseY_analyticAt_interior x hx
  have hM := WP.Analysis.V5.actual_marked_model_real_analytic P g p (inverseY x) hY
  have hfactor : AnalyticAt ℝ (realFiniteMarkedFactor P p (complexity g p) K) (inverseY x) := by
    unfold realFiniteMarkedFactor
    apply Finset.analyticAt_fun_sum
    intro j hj
    exact (actual_marked_coefficient_real_analytic P p hp j (inverseY x) hY).div_const
  exact ((hM.comp hinv).div_const).mul (hfactor.comp hinv)

lemma real_analytic_ball_germ (f : ℝ → ℝ) (x : ℝ) (hf : AnalyticAt ℝ f x) :
    ∃ (r : ℝ) (F : ℂ → ℂ), 0 < r ∧ AnalyticOnNhd ℂ F (Metric.ball x r) ∧
      ∀ u : ℝ, |u-x| < r → F u = (f u:ℂ) := by
  obtain ⟨F,hF,hFr⟩ := WP.Analysis.realAnalyticAt_complex_germ f x hf
  obtain ⟨r1,hr1,hFa⟩ := Metric.eventually_nhds_iff.mp hF.eventually_analyticAt
  obtain ⟨r2,hr2,hFt⟩ := Metric.eventually_nhds_iff.mp hFr
  refine ⟨min r1 r2,F,lt_min hr1 hr2,?_,?_⟩
  · intro z hz
    exact hFa ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))
  · intro u hu
    apply hFt
    rw [Real.dist_eq]
    exact hu.trans_le (min_le_right _ _)

theorem finite_marked_model_local_proved (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) (K : ℕ) :
    (∀ g : ℕ, ∀ x ∈ Ico (0:ℝ) xCritical,
      ∃ (r : ℝ) (F : ℂ → ℂ), 0 < r ∧
        AnalyticOnNhd ℂ F (Metric.ball x r) ∧
        ∀ u : ℝ, |u-x| < r → F u = (finiteMarkedModelValue P g p K u:ℂ)) ∧
    (∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ g : ℕ, H ≤ (complexity g p:ℝ) →
      ∀ Y ∈ Ico (0:ℝ) y₀,
      |markedF P g p (XR Y)/finiteMarkedModelValue P g p K (XR Y)-1| ≤
        C/(complexity g p:ℝ)^(K+1)) := by
  constructor
  · intro g x hx
    exact real_analytic_ball_germ _ x (finite_marked_real_model_analytic P g p K hp x hx)
  · obtain ⟨C,H,hC,hH,herr⟩ := fixed_finite_marked_relative P p hp K
    refine ⟨C,H,hC,hH,?_⟩
    intro g hg Y hY
    unfold finiteMarkedModelValue
    rw [WP.Analysis.inverseY_eq_of_root (XR Y) Y hY.2.le rfl]
    exact (herr g hg Y hY).2

end WP.HigherOrder.V5
