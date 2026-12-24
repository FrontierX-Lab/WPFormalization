import Papers.WP.Proof.Coefficients.V5TriangularUniform.ScaledKernel

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.TriangularUniform
open Set Filter MeasureTheory WP.Task2.CoefficientsWindows WP.V5.CoefficientsVolume.TriangularPMF
open scoped Topology

lemma array_scaled_kernel_tendsto (ps : ℕ→PMF ℕ) (hs ms : ℕ→ℕ) (zs : ℕ→ℝ) (c C : ℝ)
    (hc : 0<c) (hC : 0<C) (hh : ∀ j : ℕ,1≤hs j)
    (hsource : ∀ j : ℕ,TriangularHypotheses (ps j) (zs j) c C)
    (hcenter : ∀ j : ℕ,|(ms j:ℝ)-(hs j:ℝ)*lawMean (ps j)|≤1)
    (hscale : Tendsto (fun j : ℕ => (hs j:ℝ)*zs j) atTop atTop) (t : ℝ) :
    Tendsto (fun j : ℕ => scaledProbabilityKernel (ps j) (hs j) (ms j) t) atTop
      (𝓝 (Complex.exp (-(t:ℂ)^2/2))) := by
  choose ℓs _hzero hexp hR using (fun j : ℕ => source_logarithmic_remainder (ps j) (zs j) c C hC (hsource j))
  have hσ := array_fluctuationScale_tendsto ps hs zs c C hc hsource hscale
  have hθ : Tendsto (fun j : ℕ => t/fluctuationScale (ps j) (hs j)) atTop (𝓝 (0:ℝ)) := hσ.const_div_atTop t
  have hπ : ∀ᶠ j : ℕ in atTop,|t/fluctuationScale (ps j) (hs j)|≤Real.pi := by
    have hhπ := hθ.abs.eventually (gt_mem_nhds (by simpa using Real.pi_pos))
    exact hhπ.mono (fun _ hx => hx.le)
  let E : ℕ→ℂ := fun j => (hs j:ℂ)*ℓs j (t/fluctuationScale (ps j) (hs j))-
    Complex.I*(ms j:ℂ)*(t/fluctuationScale (ps j) (hs j))+(t:ℂ)^2/2
  have hErr : Tendsto E atTop (𝓝 (0:ℂ)) := by
    apply squeeze_zero_norm' _ (hσ.const_div_atTop ((C/c)*|t|^3+|t|))
    filter_upwards [hπ] with j hj
    exact scaled_logarithmic_error (ps j) (hs j) (ms j) (zs j) c C (hh j) hc hC
      (hsource j) (hcenter j) (ℓs j) (hR j) t hj
  have hExp := Complex.continuous_exp.continuousAt.tendsto.comp (hErr.sub_const ((t:ℂ)^2/2))
  simp only [zero_sub] at hExp
  rw [show -(t:ℂ)^2/2 = -((t:ℂ)^2/2) by ring]
  apply hExp.congr'
  filter_upwards [hπ] with j hj
  have hθj : t/fluctuationScale (ps j) (hs j)∈Icc (-Real.pi) Real.pi := abs_le.mp hj
  rw [scaledProbabilityKernel,ite_eq_left hj,←hexp j _ hθj,←Complex.exp_nat_mul,←Complex.exp_add]
  dsimp only [E,Function.comp_def]
  congr 1
  ring

end WP.V5.CoefficientsVolume.TriangularUniform
