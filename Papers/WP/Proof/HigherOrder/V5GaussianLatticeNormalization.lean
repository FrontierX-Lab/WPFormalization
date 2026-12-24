import Papers.WP.Proof.HigherOrder.V5GaussianPhysicalCoefficientIdentification
import Papers.WP.Proof.HigherOrder.V5PoissonExtractionNormalization

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3

lemma gaussian_actual_extractionQ_normalization (g p k : ℕ) (hs : Stable g p)
    (hp : 1 ≤ p) (hk : 1 ≤ k) :
    let h : ℝ := complexity g p
    let Y := densityY (2*(k:ℝ)/h)
    let x := XR Y
    let σ := Real.sqrt (h*euler Psi x)
    extractionQ g p k/(markedModel g p Y/Real.pi*x⁻¹^k/σ)=poissonR k/Real.sqrt (2*Real.pi) := by
  have he := extractionQ_gaussian_normalization g p k hs hp hk
  dsimp only at he ⊢
  rw [poissonR]
  convert he using 1
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end WP.HigherOrder.V5
