import Papers.WP.Proof.HigherOrder.V5GaussianFoldUniqueness
import Papers.WP.Proof.HigherOrder.V5GaussianChartGluing

set_option maxHeartbeats 1400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- The actual fold equation and its normalized axis give overlap agreement.
At the critical parameter, joint analyticity extends the ordinary uniqueness
from the punctured parameter neighborhood. No coefficient bound is assumed. -/
lemma gaussian_fold_product_overlap (s t : Set ℂ) (r : ℝ) (hr : 0 < r)
    (ell : ℂ → ℂ) (f g : ℂ × ℂ → ℂ) (hs : IsOpen s) (ht : IsOpen t)
    (hf : AnalyticOnNhd ℂ f (s ×ˢ Metric.ball 0 r))
    (hg : AnalyticOnNhd ℂ g (t ×ˢ Metric.ball 0 r))
    (hf0 : ∀ Y ∈ s, f (Y,0)=1) (hg0 : ∀ Y ∈ t, g (Y,0)=1)
    (hDf : ∀ Y ∈ s ∩ t, Y ≠ (y₀:ℂ) → deriv X Y ≠ 0)
    (hfoldf : ∀ Y ∈ s, ∀ u ∈ Metric.ball (0:ℂ) r,
      X ((y₀:ℂ)-((y₀:ℂ)-Y)*f (Y,u))=X Y*Complex.exp (Complex.I*u*ell Y))
    (hfoldg : ∀ Y ∈ t, ∀ u ∈ Metric.ball (0:ℂ) r,
      X ((y₀:ℂ)-((y₀:ℂ)-Y)*g (Y,u))=X Y*Complex.exp (Complex.I*u*ell Y)) :
    EqOn f g ((s ∩ t) ×ˢ Metric.ball 0 r) := by
  have hregular (Y : ℂ) (hYs : Y ∈ s) (hYt : Y ∈ t) (hYne : Y ≠ (y₀:ℂ)) :
      EqOn (fun u : ℂ => f (Y,u)) (fun u : ℂ => g (Y,u)) (Metric.ball 0 r) := by
    apply gaussian_fold_ball_unique Y (ell Y) r hr (sub_ne_zero.mpr hYne.symm)
      (hDf Y ⟨hYs,hYt⟩ hYne) _ _ _ _ (hf0 Y hYs) (hg0 Y hYt) (hfoldf Y hYs) (hfoldg Y hYt)
    · intro u hu
      exact (hf (Y,u) ⟨hYs,hu⟩).curry_right
    · intro u hu
      exact (hg (Y,u) ⟨hYt,hu⟩).curry_right
  intro v hv
  rcases v with ⟨Y,u⟩
  obtain ⟨⟨hYs,hYt⟩,hu⟩ := hv
  by_cases hYne : Y ≠ (y₀:ℂ)
  · exact hregular Y hYs hYt hYne hu
  have hYeq : Y=(y₀:ℂ) := not_ne_iff.mp hYne
  subst Y
  have hparam : ∀ᶠ z : ℂ in 𝓝 (y₀:ℂ), z ∈ s ∩ t := (hs.inter ht).mem_nhds ⟨hYs,hYt⟩
  have he : ∀ᶠ z : ℂ in 𝓝[≠] (y₀:ℂ), f (z,u)=g (z,u) := by
    filter_upwards [hparam.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hne
    have hzne : z ≠ (y₀:ℂ) := by simpa only [mem_compl_iff,mem_singleton_iff] using hne
    exact hregular z hz.1 hz.2 hzne hu
  have hfa : AnalyticAt ℂ (fun z : ℂ => f (z,u)) (y₀:ℂ) := (hf ((y₀:ℂ),u) ⟨hYs,hu⟩).curry_left
  have hga : AnalyticAt ℂ (fun z : ℂ => g (z,u)) (y₀:ℂ) := (hg ((y₀:ℂ),u) ⟨hYt,hu⟩).curry_left
  exact ((hfa.frequently_eq_iff_eventually_eq hga).mp he.frequently).self_of_nhds

end WP.HigherOrder.V5
