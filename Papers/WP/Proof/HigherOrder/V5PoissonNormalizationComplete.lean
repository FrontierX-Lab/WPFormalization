import Papers.WP.Proof.HigherOrder.V5PoissonIntegerGevrey
import Papers.WP.Proof.HigherOrder.V5PoissonBinetIdentity
import Papers.WP.Proof.HigherOrder.V5PoissonExtractionNormalization

noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory PowerSeries

theorem poisson_normalization_complete_proved :
    (∀ k : ℕ, 1 ≤ k →
      Real.log (Real.sqrt (2*Real.pi*k)*poissonCenter k) =
        -(∫ t in Ioi (0:ℝ), Real.exp (-(k:ℝ)*t)*
          ((1/(Real.exp t-1)-1/t+1/2)/t))) ∧
    (∃ c C B : ℝ, 0 < c ∧ 0 < C ∧ 0 < B ∧
      ∀ k K : ℕ, 1 ≤ k → (K:ℝ) ≤ c*(k:ℝ) →
        |Real.sqrt (2*Real.pi*k)*poissonCenter k-
          ∑ j ∈ Finset.range (K+1), PowerSeries.coeff j poissonStirlingSeries/(k:ℝ)^j| +
        |(Real.sqrt (2*Real.pi*k)*poissonCenter k)⁻¹-
          ∑ j ∈ Finset.range (K+1), PowerSeries.coeff j (poissonStirlingSeries⁻¹)/(k:ℝ)^j| ≤
          C*B^(K+1)*((K+1).factorial:ℝ)/(k:ℝ)^(K+1)) ∧
    (∀ a : ℝ, 0 < a → ∃ c C B H : ℝ, 0 < c ∧ 0 < C ∧ 0 < B ∧ 0 < H ∧
      ∀ (k K : ℕ) (h : ℝ), H ≤ h → a*h ≤ (k:ℝ) → (K:ℝ) ≤ c*h →
        |Real.sqrt (2*Real.pi*k)*poissonCenter k-
          ∑ j ∈ Finset.range (K+1), PowerSeries.coeff j poissonStirlingSeries/(k:ℝ)^j| +
        |(Real.sqrt (2*Real.pi*k)*poissonCenter k)⁻¹-
          ∑ j ∈ Finset.range (K+1), PowerSeries.coeff j (poissonStirlingSeries⁻¹)/(k:ℝ)^j| ≤
          C*B^(K+1)*((K+1).factorial:ℝ)/h^(K+1)) ∧
    (∀ g p k : ℕ, Stable g p → 1 ≤ p → 1 ≤ k →
      let h : ℝ := complexity g p
      let Y := densityY (2*(k:ℝ)/h)
      let x := XR Y
      let σ := Real.sqrt (h*euler Psi x)
      extractionQ g p k/(markedModel g p Y*x⁻¹^k/(Real.pi*σ)) =
        (Real.sqrt (2*Real.pi*k)*poissonCenter k)/Real.sqrt (2*Real.pi)) := by
  refine ⟨poisson_integer_log_binet,?_,poisson_scaled_normalizers_joint,
    extractionQ_gaussian_normalization⟩
  obtain ⟨C,B,hC,hB,herr⟩ := poisson_integer_normalizers_all_orders
  exact ⟨1,C,B,by norm_num,hC,hB,fun k K hk _ => herr k K hk⟩

end WP.HigherOrder.V5
