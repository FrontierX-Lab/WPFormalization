import Papers.WP.Proof.HigherOrder.V5PoissonNormalization
import Papers.WP.Proof.Volumes.CriticalPoissonScale

/-! The actual critical density tends above one, so the same inverse Poisson
normalizer and rescaled inverse Stirling series retain G1 bounds. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.Analysis.V5
lemma critical_inverse_poisson_uniform_scaled_gevrey_one (k : CriticalKernelUnits) :
    ∃ R C B c H M : ℝ, 0 < R ∧ R < y₀ ∧ 0 < C ∧ 0 < B ∧
      0 < c ∧ 0 < H ∧ 0 < M ∧ ∀ δ ∈ Ioo (0 : ℝ) R,
      let ψ : ℝ := WP.Psi (XR (y₀ - δ))
      1 ≤ ψ ∧
      (∀ j : ℕ, |PowerSeries.coeff j
        (PowerSeries.rescale ψ⁻¹ (HigherOrder.poissonStirlingSeries⁻¹))| ≤
          C * B^j * (j.factorial : ℝ)) ∧
      ∀ h : ℝ, H ≤ h → |(poissonNormalizer (h*ψ))⁻¹| ≤ M ∧
        ∀ K : ℕ, (K : ℝ) ≤ c*h →
        |(poissonNormalizer (h*ψ))⁻¹ - inversePowerTruncation
          (PowerSeries.rescale ψ⁻¹ (HigherOrder.poissonStirlingSeries⁻¹)) K h| ≤
          C * B^(K+1) * ((K+1).factorial : ℝ) / h^(K+1) := by
  obtain ⟨R,hR,hRy,hψ⟩ := k.Psi_large_near_critical
  obtain ⟨C,B,c,H,M,hC,hB,hc,hH,hM,he⟩ :=
    poissonInverse_uniform_scaled_gevrey_one_data 1 zero_lt_one
  refine ⟨R,C,B,c,H,M,hR,hRy,hC,hB,hc,hH,hM,?_⟩
  intro δ hδ
  exact ⟨(hψ δ hδ).1,he _ (hψ δ hδ).1⟩
end WP.Analysis.V5
