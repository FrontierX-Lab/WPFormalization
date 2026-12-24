import Papers.WP.Proof.V5.ShortCurves.Proofs.ZeroDensity.Core

noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External Filter
open scoped Topology

/-- Actual same-G fixed cusp increment. It uses the already proved full
uniform zero-density input, with no need for the cusp sequence to diverge. -/
theorem fixed_cusp_step_tendsto {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)(n:ℕ) :
    Tendsto (fun g:ℕ=>cuspVolume G g (n+1)/(8*Real.pi^2*(g:ℝ)*cuspVolume G g n))
      atTop (𝓝 1) := by
  have h := WP.V5.Stage1.ShortZeroDensity.mz_zero_density_uniform_cusp_ratio_proved G
    (fun _=>n) (tendsto_const_div_atTop_nhds_zero_nat (n:ℝ))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε/2) (by linarith)] with g hg
  simpa only [Real.dist_eq] using (hg n le_rfl).trans_lt (by linarith : ε/2<ε)

/-- The exact inverse cusp step, including n=0 at large genus. There is no
all-genus positivity assumption and no replacement volume function. -/
theorem fixed_inverse_cusp_step_tendsto {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)(n:ℕ) :
    Tendsto (fun g:ℕ=>8*Real.pi^2*(g:ℝ)*cuspVolume G g n/cuspVolume G g (n+1))
      atTop (𝓝 1) := by
  simpa only [inv_one,inv_div] using
    (fixed_cusp_step_tendsto G n).inv₀ (by norm_num : (1:ℝ)≠0)

end WP.V5.Spectral.LeadingPantsVolumeProof
