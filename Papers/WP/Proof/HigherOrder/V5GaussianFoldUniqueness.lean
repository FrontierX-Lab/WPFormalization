import Papers.WP.Proof.Analysis.PhysicalComplexInverse

set_option maxHeartbeats 1000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

lemma gaussian_fold_germ_unique (Y ell : ℂ) (hδ : (y₀:ℂ)-Y ≠ 0)
    (hDX : deriv X Y ≠ 0) (q1 q2 : ℂ → ℂ)
    (h1 : AnalyticAt ℂ q1 0) (h2 : AnalyticAt ℂ q2 0) (h10 : q1 0=1) (h20 : q2 0=1)
    (hf1 : ∀ᶠ u : ℂ in 𝓝 0,
      X ((y₀:ℂ)-((y₀:ℂ)-Y)*q1 u)=X Y*Complex.exp (Complex.I*u*ell))
    (hf2 : ∀ᶠ u : ℂ in 𝓝 0,
      X ((y₀:ℂ)-((y₀:ℂ)-Y)*q2 u)=X Y*Complex.exp (Complex.I*u*ell)) :
    q1 =ᶠ[𝓝 0] q2 := by
  have hX : AnalyticAt ℂ X Y := X_differentiable.analyticAt Y
  let R := hX.hasStrictDerivAt.localInverse X (deriv X Y) Y hDX
  have hleft : ∀ᶠ z : ℂ in 𝓝 Y, R (X z)=z := hX.hasStrictDerivAt.eventually_left_inverse hDX
  let z1 : ℂ → ℂ := fun u => (y₀:ℂ)-((y₀:ℂ)-Y)*q1 u
  let z2 : ℂ → ℂ := fun u => (y₀:ℂ)-((y₀:ℂ)-Y)*q2 u
  have hz10 : z1 0=Y := by dsimp only [z1];rw [h10];ring
  have hz20 : z2 0=Y := by dsimp only [z2];rw [h20];ring
  have hz1 : Tendsto z1 (𝓝 0) (𝓝 Y) := by
    have hc : ContinuousAt z1 0 := continuousAt_const.sub (continuousAt_const.mul h1.continuousAt)
    simpa only [hz10] using hc.tendsto
  have hz2 : Tendsto z2 (𝓝 0) (𝓝 Y) := by
    have hc : ContinuousAt z2 0 := continuousAt_const.sub (continuousAt_const.mul h2.continuousAt)
    simpa only [hz20] using hc.tendsto
  filter_upwards [hz1.eventually hleft,hz2.eventually hleft,hf1,hf2] with u hl1 hl2 hfold1 hfold2
  have hz : z1 u=z2 u := hl1.symm.trans ((congrArg R (hfold1.trans hfold2.symm)).trans hl2)
  have hm : ((y₀:ℂ)-Y)*q1 u=((y₀:ℂ)-Y)*q2 u := by
    dsimp only [z1,z2] at hz
    linear_combination -hz
  exact mul_left_cancel₀ hδ hm

lemma gaussian_fold_ball_unique (Y ell : ℂ) (r : ℝ) (hr : 0 < r)
    (hδ : (y₀:ℂ)-Y ≠ 0) (hDX : deriv X Y ≠ 0) (q1 q2 : ℂ → ℂ)
    (h1 : AnalyticOnNhd ℂ q1 (Metric.ball 0 r)) (h2 : AnalyticOnNhd ℂ q2 (Metric.ball 0 r))
    (h10 : q1 0=1) (h20 : q2 0=1)
    (hf1 : ∀ u ∈ Metric.ball (0:ℂ) r,
      X ((y₀:ℂ)-((y₀:ℂ)-Y)*q1 u)=X Y*Complex.exp (Complex.I*u*ell))
    (hf2 : ∀ u ∈ Metric.ball (0:ℂ) r,
      X ((y₀:ℂ)-((y₀:ℂ)-Y)*q2 u)=X Y*Complex.exp (Complex.I*u*ell)) :
    EqOn q1 q2 (Metric.ball 0 r) := by
  have h0 : (0:ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hball : ∀ᶠ u : ℂ in 𝓝 0, u ∈ Metric.ball (0:ℂ) r := Metric.ball_mem_nhds (0:ℂ) hr
  have he := gaussian_fold_germ_unique Y ell hδ hDX q1 q2 (h1 0 h0) (h2 0 h0) h10 h20
    (hball.mono hf1) (hball.mono hf2)
  exact h1.eqOn_of_preconnected_of_frequently_eq h2 (convex_ball (0:ℂ) r).isPreconnected h0
    (he.filter_mono nhdsWithin_le_nhds).frequently

end WP.HigherOrder.V5
