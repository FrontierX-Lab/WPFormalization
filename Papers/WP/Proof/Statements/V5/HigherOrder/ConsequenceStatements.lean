import Papers.WP.Proof.HigherOrder.V5PoissonNormalizationComplete
import Papers.WP.Proof.HigherOrder.V5PainleveCoefficientComplete
import Papers.WP.Proof.HigherOrder.V5CoefficientLawEndpointScales
import Papers.WP.Proof.HigherOrder.V5LeadingModelIdentities
import Papers.WP.Proof.HigherOrder.V5CriticalEulerLimits
import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.HigherOrder.Extraction
import Papers.WP.Proof.Statements.ConvolutionDefinitions

/-! Complete source bundles where an existing theorem covered only a displayed
main formula. All actual quantities and fixed-before-varying constants remain explicit. -/
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped Topology BigOperators
namespace WP.V5.Task2.HigherOrder
open WP WP.HigherOrder

/-- All scalar normalizations in the introduction/Section11 leading-model identity. -/
theorem leading_model_identification :
    (∀ Y ∈ Ico (0:ℝ) y₀, r Y = 2*Delta Y ∧
      A Y*a Y*r Y = action Y/Real.sqrt (Delta Y) ∧
      r Y*A Y*Theta Y = varpi Y^2 ∧ Z Y = Real.sqrt 2*action Y) ∧
    varpi 0 = 1 ∧
    (∀ h : ℝ, 0 < h →
      ContinuousWithinAt (fun k : ℝ => if k = 0 then 1 else
        Real.rpow (k/(Real.exp 1*XR (densityY (2*k/h)))) k) (Ici 0) 0 ∧
      ContinuousWithinAt (fun k : ℝ => if k = 0 then 1 else
        Real.sqrt (k/(h*euler Psi (XR (densityY (2*k/h)))))) (Ici 0) 0) ∧
    (∀ g k : ℕ, 2 ≤ g → leadingVolume g (k+1) =
      (2*Real.pi^2)^(dimension g (k+1))*(k.factorial:ℝ)*extractionQ g 1 k) ∧
    (∀ g : ℕ, 2 ≤ g → leadingVolume g 0 =
      Real.Gamma (2*(g:ℝ)-2)*(4*Real.pi^2)^(2*g-3)/Real.sqrt (Real.pi*g)) := by
  exact WP.HigherOrder.V5.leading_model_identification_proved

/-- The entire Poisson normalizer claim, including its exact logarithmic integral. -/
theorem poisson_normalization_complete :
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
  exact WP.HigherOrder.V5.poisson_normalization_complete_proved

/-- Coefficient contour, falling-Gamma G1 remainder and its canonical g-inverse re-expansion. -/
theorem painleve_coefficient_complete (G : External.PainleveAnalytic.GIKMData) :
    (∃ ξ₀ C D : ℝ, 0 < ξ₀ ∧ 0 < C ∧ 0 < D ∧ ∀ g : ℕ, 2 ≤ g →
      IntegrableOn (fun ξ : ℝ => ((Real.exp (-ξ)*Real.rpow ξ (2*(g:ℝ)-3/2):ℝ):ℂ)*
        normalizedPainleveJump G ξ) (Ioi ξ₀) ∧
      ‖(External.normalizedZeroInstanton g:ℂ)-
        (∫ ξ in Ioi ξ₀, ((Real.exp (-ξ)*Real.rpow ξ (2*(g:ℝ)-3/2):ℝ):ℂ)*
          normalizedPainleveJump G ξ)/(Real.Gamma (2*(g:ℝ)-1/2):ℂ)‖ ≤
          C*D^g/Real.Gamma (2*(g:ℝ)-1/2)) ∧
    (∃ c C B : ℝ, 0 < c ∧ 0 < C ∧ 0 < B ∧ ∀ g K : ℕ,
      2 ≤ g → (K:ℝ) ≤ c*(g:ℝ) →
      |External.normalizedZeroInstanton g-
        ∑ j ∈ Finset.range (K+1), (jumpCoefficient j:ℝ)*
          Real.Gamma (2*(g:ℝ)-1/2-(j:ℝ))/Real.Gamma (2*(g:ℝ)-1/2)| ≤
          C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1) ∧
      |External.normalizedZeroInstanton g-
        ∑ j ∈ Finset.range (K+1), PowerSeries.coeff j
          (complexityShift 1 (PowerSeries.rescale (1/2:ℝ) endpointZ))/(g:ℝ)^j| ≤
          C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1)) := by
  exact WP.HigherOrder.V5.painleve_coefficient_complete_proved G

/-- CG13's complete endpoint values and all normalized Euler derivative limits. -/
theorem first_extracted_critical_complete (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    extractedCoefficient P p 1 y₀ = -(p:ℝ)^2/8+p/2-37/60 ∧
    extractedCoefficient P 1 1 y₀ = -29/120 ∧
    (∀ m : ℕ, 2 ≤ m →
      Tendsto (fun x : ℝ => ((euler^[m]) extractionS) x/
        (Real.sqrt (euler Psi x))^m) (𝓝[<] xCritical)
        (𝓝 (Real.rpow (5/4:ℝ) (1-(m:ℝ)/2)*((m-1).factorial:ℝ)))) ∧
    (∀ m : ℕ, 1 ≤ m →
      Tendsto (fun x : ℝ => ((euler^[m]) (fun t => Real.log (extractionB p t))) x/
        (Real.sqrt (euler Psi x))^m) (𝓝[<] xCritical)
        (𝓝 (-(p:ℝ)/4*((m-1).factorial:ℝ)*Real.rpow (5/4:ℝ) (-(m:ℝ)/2)))) := by
  exact WP.V5.Stage1.EasyNumerical.first_extracted_critical_complete_proved P p hp

/-- The complete TL36 endpoint expansions and compact derivative bounds. -/
theorem coefficient_law_endpoint_scales (P : PsiTheory) :
    (fun x : ℝ => (universalV P x).re-1-x) =O[𝓝[>] (0:ℝ)] (fun x => x^2) ∧
    (∀ j : ℕ, j ≤ 2 → (fun x : ℝ => ((euler^[j]) Psi) x-2*x)
      =O[𝓝[>] (0:ℝ)] (fun x => x^2)) ∧
    (fun x : ℝ => Psi x/(5/(4*(1-x/xCritical)))-1)
      =O[𝓝[<] xCritical] (fun x => Real.sqrt (1-x/xCritical)) ∧
    (fun x : ℝ => euler Psi x/(5/(4*(1-x/xCritical)^2))-1)
      =O[𝓝[<] xCritical] (fun x => Real.sqrt (1-x/xCritical)) ∧
    (fun x : ℝ => ((euler^[2]) Psi) x)
      =O[𝓝[<] xCritical] (fun x => (1-x/xCritical)⁻¹^3) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → b < xCritical →
      (∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc a b, |((euler^[m]) Psi) x| ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc a b, c ≤ euler Psi x)) := by
  exact WP.HigherOrder.V5.coefficient_law_endpoint_scales_proved P

end WP.V5.Task2.HigherOrder
