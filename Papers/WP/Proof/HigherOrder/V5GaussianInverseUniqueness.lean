import Papers.WP.Proof.HigherOrder.V5GaussianJointLocalInverse

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

lemma gaussian_inverse_germ_unique (W f g : ℂ → ℂ) (hW : AnalyticAt ℂ W 0)
    (hDW : deriv W 0 ≠ 0) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hf0 : f 0=0) (hg0 : g 0=0)
    (hfeq : ∀ᶠ w : ℂ in 𝓝 0, W (f w)=w)
    (hgeq : ∀ᶠ w : ℂ in 𝓝 0, W (g w)=w) : f =ᶠ[𝓝 0] g := by
  let Wi := hW.hasStrictDerivAt.localInverse W (deriv W 0) 0 hDW
  have hleft : ∀ᶠ u : ℂ in 𝓝 0, Wi (W u)=u := hW.hasStrictDerivAt.eventually_left_inverse hDW
  have hft : Tendsto f (𝓝 0) (𝓝 (0:ℂ)) := by simpa only [hf0] using hf.continuousAt.tendsto
  have hgt : Tendsto g (𝓝 0) (𝓝 (0:ℂ)) := by simpa only [hg0] using hg.continuousAt.tendsto
  filter_upwards [hft.eventually hleft,hgt.eventually hleft,hfeq,hgeq] with w hf hg hfw hgw
  rw [hfw] at hf
  rw [hgw] at hg
  exact hf.symm.trans hg

lemma gaussian_inverse_ball_unique (W f g : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hW : AnalyticAt ℂ W 0) (hDW : deriv W 0 ≠ 0)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r))
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 r)) (hf0 : f 0=0) (hg0 : g 0=0)
    (hfeq : ∀ w ∈ Metric.ball (0:ℂ) r, W (f w)=w)
    (hgeq : ∀ w ∈ Metric.ball (0:ℂ) r, W (g w)=w) :
    EqOn f g (Metric.ball 0 r) := by
  have h0 : (0:ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hball : ∀ᶠ w : ℂ in 𝓝 0, w ∈ Metric.ball (0:ℂ) r := Metric.ball_mem_nhds 0 hr
  have he := gaussian_inverse_germ_unique W f g hW hDW (hf 0 h0) (hg 0 h0) hf0 hg0
    (hball.mono (fun w hw => hfeq w hw)) (hball.mono (fun w hw => hgeq w hw))
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_ball (0:ℂ) r).isPreconnected h0 he

end WP.HigherOrder.V5
