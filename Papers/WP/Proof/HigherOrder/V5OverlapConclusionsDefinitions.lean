import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining3.GaussianConclusions

noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped Topology BigOperators
namespace WP.V5.Task2.HigherOrder.Remaining3
open WP WP.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

/-- Same-model overlap, actual genus/cusp lattice, common analytic extracted
family and the source simultaneous absorption of the residual exponential. -/
def OverlapConclusions (P : PsiTheory) (p : ℕ) (Ω U : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
    (ν0 νstar κ a H : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc νstar)
    (ΩP ΩA : Set ℂ) (A : ℕ → ℂ → ℂ) (Cf Bf cp cprime Hfinal Cexp aexp : ℝ) : Prop :=
  IsOpen ΩP ∧ Convex ℝ ΩP ∧ ΩP ⊆ Ω ∧
  (∀ Y ∈ Icc (0 : ℝ) (densityY (2*νstar)), (Y : ℂ) ∈ ΩP) ∧
  (∀ z ∈ ΩP, X z ∈ U ∧ ‖originPoissonParameter S z‖ < ν0) ∧
  ΩA = ΩP ∪ D.domain ∧ IsOpen ΩA ∧
  (∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ ΩA) ∧
  0 < Cf ∧ 1 ≤ Bf ∧ 0 < cprime ∧ cprime < cp ∧ Bf*cprime < 1 ∧
  H ≤ Hfinal ∧ 1/cp ≤ Hfinal ∧ 0 < Cexp ∧ 0 < aexp ∧
  (∀ n, AnalyticOnNhd ℂ (A n) ΩA) ∧
  (∀ n z, z ∈ ΩA → ‖A n z‖ ≤ Cf*Bf^n*(n.factorial : ℝ)) ∧
  (∀ n z, z ∈ ΩP → A n z = originExtractedCoefficientFamily P p S Bc L Z n z) ∧
  (∀ n z, z ∈ D.domain → A n z = gaussianExtractedCandidate L D n z) ∧
  (∀ n z, z ∈ ΩP ∩ D.domain →
    originExtractedCoefficientFamily P p S Bc L Z n z = gaussianExtractedCandidate L D n z) ∧
  (∀ n Y, Y ∈ Icc (0 : ℝ) y₀ → A n Y = (extractedCoefficient P p n Y : ℂ)) ∧
  (∀ n, ContinuousOn (extractedCoefficient P p n) (Icc (0 : ℝ) y₀)) ∧
  (∀ Y ∈ Icc (0 : ℝ) (densityY (2*νstar)), originPoissonParameter S Y = (density Y/2 : ℂ)) ∧
  (∀ n Y, Y ∈ Ioo (densityY νstar) (densityY (2*νstar)) →
    originExtractedCoefficientFamily P p S Bc L Z n Y = gaussianExtractedCandidate L D n Y) ∧
  (∀ n Y, Y ∈ Ioo (0 : ℝ) (densityY (2*νstar)) →
    originExtractedCoefficientFamily P p S Bc L Z n Y = (rawExtractedCoefficient P p n Y : ℂ)) ∧
  (∀ Y ∈ Ioo (densityY νstar) (densityY (2*νstar)),
    Tendsto (latticeParameter p Y) atTop (𝓝 Y) ∧
    ∀ᶠ g : ℕ in atTop,
      Stable g p ∧ Hfinal ≤ (complexity g p : ℝ) ∧ 1 ≤ latticeCuspIndex p Y g ∧
      latticeParameter p Y g ∈ Ioo (densityY νstar) (densityY (2*νstar)) ∧
      (complexity g p : ℝ)*Psi (XR (latticeParameter p Y g)) = (latticeCuspIndex p Y g : ℝ)) ∧
  (∀ j : ℕ,
    (∀ i : ℕ, i < j → ∀ Y ∈ Icc (densityY νstar) (densityY (2*νstar)),
      originExtractedCoefficientFamily P p S Bc L Z i Y = gaussianExtractedCandidate L D i Y) →
    ∃ Cj Hj : ℝ, 0 < Cj ∧ H ≤ Hj ∧ ∀ g k : ℕ, Stable g p →
      Hj ≤ (complexity g p : ℝ) →
      νstar/2 ≤ (k : ℝ)/(complexity g p : ℝ) → (k : ℝ)/(complexity g p : ℝ) ≤ νstar →
      let Y := densityY (2*(k : ℝ)/(complexity g p : ℝ))
      ‖originExtractedCoefficientFamily P p S Bc L Z j Y-gaussianExtractedCandidate L D j Y‖ ≤
        Cj/(complexity g p : ℝ)) ∧
  (∀ g k : ℕ, Stable g p → Hfinal ≤ (complexity g p : ℝ) →
    let h : ℝ := complexity g p
    let Y := densityY (2*(k : ℝ)/h)
    (k : ℝ)/h ≤ νstar →
    WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k/(extractionQ g p k : ℂ) =
      poissonFamilyOperator (fun s => originPoissonAmplitude P p s Bc L Z) ⌊κ*h⌋₊ h k/
        poissonLeadingAmplitude P p Bc L Z ((k : ℝ)/h) ∧
    ∀ K : ℕ, (K : ℝ) ≤ cp*h →
      ‖WP.coeff (sourceMarkedFunction P g p) k/(extractionQ g p k : ℂ)-
        ∑ n ∈ Finset.range (K+1), originExtractedCoefficientFamily P p S Bc L Z n Y/(h : ℂ)^n‖ ≤
          Cf*Bf^(K+1)*((K+1).factorial : ℝ)/h^(K+1)+Cf*Real.exp (-a*h)) ∧
  (∀ g k : ℕ, Stable g p → Hfinal ≤ (complexity g p : ℝ) →
    let h : ℝ := complexity g p
    let Y := densityY (2*(k : ℝ)/h)
    νstar/2 ≤ (k : ℝ)/h → ∀ K : ℕ, (K : ℝ) ≤ cp*h →
      ‖WP.coeff (sourceMarkedFunction P g p) k/(extractionQ g p k : ℂ)-
        ∑ n ∈ Finset.range (K+1), gaussianExtractedCandidate L D n Y/(h : ℂ)^n‖ ≤
          Cf*Bf^(K+1)*((K+1).factorial : ℝ)/h^(K+1)+Cf*Real.exp (-a*h)) ∧
  (∀ h : ℝ, 0 < h → ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ 2*cp*h →
    Real.exp (-(N : ℝ)*Real.log (Real.exp 1*h/N)) ≤ Bf^N*(N.factorial : ℝ)/h^N ∧
    Real.exp (-2*cp*Real.log (Real.exp 1/(2*cp))*h) ≤
      Real.exp (-(N : ℝ)*Real.log (Real.exp 1*h/N)) ∧
    Real.exp (-a*h) ≤ Bf^N*(N.factorial : ℝ)/h^N) ∧
  (∀ g k K : ℕ, Stable g p → Hfinal ≤ (complexity g p : ℝ) →
    (K : ℝ) ≤ cp*(complexity g p : ℝ) →
    let h : ℝ := complexity g p
    let Y := densityY (2*(k : ℝ)/h)
    ‖WP.coeff (sourceMarkedFunction P g p) k/(extractionQ g p k : ℂ)-
      ∑ n ∈ Finset.range (K+1), A n Y/(h : ℂ)^n‖ ≤
        Cf*Bf^(K+1)*((K+1).factorial : ℝ)/h^(K+1)) ∧
  (∀ g k : ℕ, Stable g p → Hfinal ≤ (complexity g p : ℝ) →
    let h : ℝ := complexity g p
    let Y := densityY (2*(k : ℝ)/h)
    ‖WP.coeff (sourceMarkedFunction P g p) k/(extractionQ g p k : ℂ)-
      ∑ n ∈ Finset.range (⌊cprime*h⌋₊+1), A n Y/(h : ℂ)^n‖ ≤ Cexp*Real.exp (-aexp*h))

end WP.V5.Task2.HigherOrder.Remaining3
