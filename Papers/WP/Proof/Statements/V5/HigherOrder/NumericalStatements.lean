import Papers.WP.Proof.HigherOrder.V5CoefficientCentralLimit
import Papers.WP.Proof.Analysis.V5NormalizedRadius.NormalizedRadiusProof
import Papers.WP.Proof.Volumes.V5InverseCusp.InverseCuspProof
import Papers.WP.Proof.HigherOrder.V5ProfileAndCoefficientLaw
import Papers.WP.Proof.Volumes.V5VolumeRatioPower
import Papers.WP.Proof.Volumes.V5IntegratedCharacteristicTail
import Papers.WP.Proof.HigherOrder.V5UnmarkedFirstCorrection
import Papers.WP.Proof.HigherOrder.V5FirstExtractedComplete
import Papers.WP.Proof.Volumes.V5VolumeRatiosProof
import Papers.WP.Proof.Volumes.FixedGenusNormalization
import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.HigherOrder.Extraction
import Papers.WP.Proof.Volumes.MarkedFourierInversion

/-! Formula and intermediate-estimate initialization on the existing numerical
WP model. PsiTheory remains explicit. No geometric realization is claimed. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace WP.V5.Task2.HigherOrder
open WP WP.HigherOrder

/-- The three actual numerical WP ratios. -/
def volumeB (P : PsiTheory) (g n : ℕ) : ℝ :=
  volumeModel P g n/volumeModel P (g-1) (n+2)
def volumeC (P : PsiTheory) (g n : ℕ) : ℝ :=
  volumeModel P g (n+1)/(2*(g:ℝ)*volumeModel P g n)
def volumeD (P : PsiTheory) (g n : ℕ) : ℝ :=
  volumeModel P g n^2/(volumeModel P g (n-1)*volumeModel P g (n+1))

/-- The weak limits quantify every cusp count after a single genus threshold. -/
theorem volume_ratio_limits (P : PsiTheory) :
    ∀ ε : ℝ, 0 < ε → ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      (∀ n : ℕ, |volumeB P g n/profileB ((n:ℝ)/g)-1| < ε ∧
        |volumeC P g n/profileC ((n:ℝ)/g)-1| < ε) ∧
      (∀ n : ℕ, 1 ≤ n → |volumeD P g n-1| < ε) := by
  simpa only [volumeB,volumeC,volumeD] using WP.V5.Stage1.VolumeRatios.volume_ratio_limits_proved P

/-- The full rate and both high-density equivalents of Theorem1.3. -/
theorem volume_ratios_complete (P : PsiTheory) :
    (∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      (∀ n : ℕ, |volumeB P g n/profileB ((n:ℝ)/g)-1| ≤ C/(g:ℝ) ∧
        |volumeC P g n/profileC ((n:ℝ)/g)-1| ≤ C/(g:ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n → |volumeD P g n-1| ≤ C/(g:ℝ))) ∧
    (∀ gs ns : ℕ → ℕ, Tendsto gs atTop atTop →
      Tendsto (fun m => (ns m:ℝ)/(gs m:ℝ)) atTop atTop →
      Tendsto (fun m => volumeB P (gs m) (ns m)/
        (Real.pi^2/(3*Real.sqrt 5*(2*Real.sqrt y₀))*Real.sqrt ((ns m:ℝ)/(gs m:ℝ))))
          atTop (𝓝 1) ∧
      Tendsto (fun m => volumeC P (gs m) (ns m)/
        (Real.pi^2/xCritical*((ns m:ℝ)/(gs m:ℝ)))) atTop (𝓝 1)) := by
  simpa only [volumeB,volumeC,volumeD] using WP.V5.Stage1.VolumeRatios.volume_ratios_complete_proved P

/-- The uncorrected Gaussian coefficients contain no marked correction factors. -/
def gaussianModelCoefficient (p j : ℕ) (x : ℝ) : ℝ :=
  gaussianFunctional (extractionExpPolynomial p x (2*j))

/-- The literal threshold-b pattern: the free coordinates have d_i at least b. -/
def thresholdPattern {p : ℕ} (b : ℕ) (d : Fin p → ℕ) : Fin p → Option (Fin b) :=
  fun i => if h : d i < b then some ⟨d i,h⟩ else none

/-- Polynomiality in the free coordinates, without a theorem of existence. -/
def PolynomialOnThresholdStrata {p : ℕ} (b : ℕ) (f : (Fin p → ℕ) → ℝ) : Prop :=
  ∃ F : (Fin p → Option (Fin b)) → MvPolynomial (Fin p) ℝ,
    (∀ σ i, σ i ≠ none → i ∉ (F σ).vars) ∧
    ∀ d, f d = MvPolynomial.eval (fun i => (d i:ℝ)) (F (thresholdPattern b d))

/-- The positive-parameter formula before the subsequent density reparametrization. -/
def profileBParameter (Y : ℝ) : ℝ := Real.pi^2/(4*Delta Y)
def profileCParameter (Y : ℝ) : ℝ :=
  if Y = 0 then 4*Real.pi^2 else density Y*Real.pi^2/XR Y

/-- The actual centered exponential moment series of the coefficient law. -/
def centeredMGF (P : PsiTheory) (g p : ℕ) (x u : ℝ) : ℝ :=
  let h : ℝ := complexity g p
  let μ := h*Psi x
  let σ := Real.sqrt (h*euler Psi x)
  ∑' k : ℕ, cuspMass P g p k x*Real.exp (u*((k:ℝ)-μ)/σ)

/-- QL2 includes existence of the actual moment sum on its whole real window. -/
theorem real_mgf_error (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ c C M₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < M₀ ∧
    ∀ g : ℕ, Stable g p → ∀ x ∈ Ioo (0:ℝ) xCritical,
      let h : ℝ := complexity g p
      let μ := h*Psi x
      let σ := Real.sqrt (h*euler Psi x)
      let M := min h μ
      M₀ ≤ M → ∀ u : ℝ, |u| ≤ c*Real.sqrt M →
        Summable (fun k : ℕ => cuspMass P g p k x*Real.exp (u*((k:ℝ)-μ)/σ)) ∧
        |Real.log (centeredMGF P g p x u)-u^2/2| ≤ C/Real.sqrt M*(|u|+|u|^3) := by
  exact WP.V5.Stage1.CoefficientCLT.real_mgf_error_proved P p hp

/-- QL5 is a tail estimate for the actual characteristic function, before the local limit. -/
theorem integrated_characteristic_tail (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ c₀ c₁ C M₀ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < C ∧ 0 < M₀ ∧
    ∀ g : ℕ, Stable g p → ∀ x ∈ Ioo (0:ℝ) xCritical,
      let h : ℝ := complexity g p
      let μ := h*Psi x
      let σ := Real.sqrt (h*euler Psi x)
      let M := min h μ
      M₀ ≤ M → ∀ T : ℝ, 1 ≤ T → T ≤ c₁*Real.sqrt M →
      (∫ t in {t : ℝ | T < |t| ∧ |t| ≤ Real.pi*σ},
        ‖markedPGF P g p x (Complex.exp ((t/σ:ℝ)*Complex.I))‖) ≤
          C*Real.exp (-c₀*T^2)+C*Real.exp (-c₀*h) := by
  exact WP.V5.Stage1.CoefficientLaw.integrated_characteristic_tail_proved P p hp

/-- QL6's unused power-rate illustration; one positive power is fixed before g,n. -/
theorem volume_ratio_power_illustration (P : PsiTheory) :
    ∃ κ C H : ℝ, 0 < κ ∧ 0 < C ∧ 0 < H ∧
    ∀ g n : ℕ, 2 ≤ g → 2 ≤ n →
      let h : ℝ := 2*(g:ℝ)-1
      let k : ℝ := n-1
      let M := min h k
      let Y := densityY (2*k/h)
      H ≤ M →
        |volumeB P g n/(Real.pi^2/(2*r Y))-1| ≤ C*Real.rpow M (-κ) ∧
        |volumeC P g n/(Real.pi^2*k/((g:ℝ)*XR Y))-1| ≤ C*Real.rpow M (-κ) := by
  exact WP.V5.Stage1.EasyNumerical.volume_ratio_power_illustration_proved P

/-- The complete normalized-radius estimates, with genuine analytic real traces. -/
theorem normalized_radius (p : ℕ) (hp : 1 ≤ p) :
    ∃ c₀ c C : ℝ, 0 < c₀ ∧ 0 < c ∧ 0 < C ∧
    ∀ x ∈ Ioo (0:ℝ) xCritical,
      let ρ := c₀*min 1 (1-x/xCritical)
      (∃ φ ψ : ℂ → ℂ,
        AnalyticOnNhd ℂ φ (Metric.closedBall 0 ρ) ∧
        AnalyticOnNhd ℂ ψ (Metric.closedBall 0 ρ) ∧
        (∀ s : ℝ, |s| ≤ ρ →
          φ s = ((extractionS (x*Real.exp s)-extractionS x-Psi x*s:ℝ):ℂ) ∧
          ψ s = ((Real.log (extractionB p (x*Real.exp s))-Real.log (extractionB p x):ℝ):ℂ)) ∧
        (∀ z : ℂ, ‖z‖ ≤ ρ → ‖φ z‖+‖ψ z‖ ≤ C*x) ∧
        (∀ h : ℝ, 1 ≤ h →
          let k := h*Psi x
          let M := min h k
          let σ := Real.sqrt (h*euler Psi x)
          c*Real.sqrt M ≤ σ*ρ ∧
          c*σ^2 ≤ h*x/ρ^2 ∧ h*x/ρ^2 ≤ C*σ^2 ∧
          (∀ w : ℂ, ‖w‖ ≤ σ*ρ → h*‖φ (w/σ)‖ ≤ C*‖w‖^2 ∧
            ‖ψ (w/σ)‖ ≤ C*‖w‖))) ∧
      (∀ m : ℕ, 2 ≤ m →
        |((euler^[m]) extractionS) x| ≤ C*(m.factorial:ℝ)*x/ρ^m) ∧
      (∀ m : ℕ, 1 ≤ m →
        |((euler^[m]) (fun t => Real.log (extractionB p t))) x| ≤ C*(m.factorial:ℝ)*x/ρ^m) ∧
      (∀ h : ℝ, 1 ≤ h →
        let M := min h (h*Psi x)
        let σ := Real.sqrt (h*euler Psi x)
        (∀ m : ℕ, 3 ≤ m →
          h*|((euler^[m]) extractionS) x|/σ^m ≤
            C*(m.factorial:ℝ)*Real.rpow (σ*ρ) (2-(m:ℝ)) ∧
          C*(m.factorial:ℝ)*Real.rpow (σ*ρ) (2-(m:ℝ)) ≤
            C*(m.factorial:ℝ)*Real.rpow c (2-(m:ℝ))*Real.rpow M (1-(m:ℝ)/2)) ∧
        (∀ m : ℕ, 1 ≤ m →
          |((euler^[m]) (fun t => Real.log (extractionB p t))) x|/σ^m ≤
            C*(m.factorial:ℝ)/(σ*ρ)^m ∧
          C*(m.factorial:ℝ)/(σ*ρ)^m ≤
            C*(m.factorial:ℝ)/c^m*Real.rpow M (-(m:ℝ)/2))) := by
  exact WP.V5.Stage1.NormalizedRadius.normalized_radius_proved p hp

/-- The exact two displayed EGF identities at their original index n-1. -/
theorem volume_coefficient_identity (P : PsiTheory) (g n : ℕ) (hg : 2 ≤ g) (hn : 1 ≤ n) :
    realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) =
      volumeModel P g n/((2*Real.pi^2)^(dimension g n)*((n-1).factorial:ℝ)) ∧
    realCoeff (iteratedDeriv 3 (Phi P (g-1))) (n-1) =
      volumeModel P (g-1) (n+2)/((2*Real.pi^2)^(dimension (g-1) (n+2))*((n-1).factorial:ℝ)) := by
  have hfirst : n-1+1 = n := by omega
  have hthird : n-1+3 = n+2 := by omega
  constructor
  · simpa only [hfirst] using WP.FixedGenus.derivative_coefficient_volume P g 1 (n-1)
  · simpa only [hthird] using WP.FixedGenus.derivative_coefficient_volume P (g-1) 3 (n-1)

/-- The full unmarked first correction, including its second-order remainder. -/
theorem unmarked_first_correction (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |volumeModel P g 0/leadingVolume g 0-
        (1+(7/12-17/(6*Real.pi^2))/(g:ℝ))| ≤ C/(g:ℝ)^2 := by
  exact WP.V5.Stage1.FirstCoefficients.unmarked_first_correction_proved P

/-- The complete CG12 identity, zero-pole removability and uniform first-order remainder. -/
theorem first_extracted_complete (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    (∀ Y ∈ Ioo (0:ℝ) y₀,
      extractedCoefficient P p 1 Y = markedCoefficient P p 1 Y -
      (((euler^[2]) (fun t => Real.log (extractionB p t))) (XR Y) +
        ((euler (fun t => Real.log (extractionB p t))) (XR Y))^2)/(2*euler Psi (XR Y)) +
      (euler (fun t => Real.log (extractionB p t))) (XR Y)*((euler^[2]) Psi) (XR Y)/
        (2*(euler Psi (XR Y))^2) +
      ((euler^[3]) Psi) (XR Y)/(8*(euler Psi (XR Y))^2) -
      5*(((euler^[2]) Psi) (XR Y))^2/(24*(euler Psi (XR Y))^3)+1/(12*Psi (XR Y))) ∧
    (∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A 0 = (extractedCoefficient P p 1 0:ℂ) ∧
      ∀ᶠ Y : ℝ in 𝓝[>] (0:ℝ), A (Y:ℂ) = (rawExtractedCoefficient P p 1 Y:ℂ)) ∧
    (∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ g k : ℕ, H ≤ (complexity g p:ℝ) →
      |realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k-
        (1+extractedCoefficient P p 1 (densityY (2*(k:ℝ)/(complexity g p:ℝ)))/
          (complexity g p:ℝ))| ≤ C/(complexity g p:ℝ)^2) := by
  exact WP.V5.Stage1.FirstCoefficients.first_extracted_complete_proved P p hp

/-- CDF of the actual centered coefficient law, without assuming a law interface. -/
def centeredCoefficientCDF (P : PsiTheory) (g p : ℕ) (x t : ℝ) : ℝ :=
  let h : ℝ := complexity g p
  let μ := h*Psi x
  let σ := Real.sqrt (h*euler Psi x)
  ∑' k : ℕ, if ((k:ℝ)-μ)/σ ≤ t then cuspMass P g p k x else 0

/-- The error in the genuine finite-genus logarithmic derivative. -/
def markedDerivativeError (P : PsiTheory) (g p : ℕ) (x : ℝ) : ℝ :=
  euler (fun z => Real.log (markedF P g p z)) x-(complexity g p:ℝ)*Psi x

/-- Nonnegativity and normalization are conclusions for the actual masses. -/
theorem coefficient_law (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical) :
    (∀ k, 0 ≤ cuspMass P g p k x) ∧ HasSum (fun k => cuspMass P g p k x) 1 := by
  exact WP.V5.Stage1.EasyNumerical.coefficient_law_proved P g p hp hs x hx

/-- The CLT, log-mgf limit and the exact integrated finite-genus error. -/
theorem coefficient_central_limit (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    (∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      (∀ x ∈ Ioo (0:ℝ) xCritical, |markedDerivativeError P g p x| ≤ C*Psi x) ∧
      (∀ x ∈ Ioo (0:ℝ) xCritical, ∀ u : ℝ,
        let h : ℝ := complexity g p
        let σ := Real.sqrt (h*euler Psi x)
        x*Real.exp (u/σ) ∈ Ioo (0:ℝ) xCritical →
        Real.log (centeredMGF P g p x u) =
          ∫ s in (0:ℝ)..(u/σ),
            h*Psi (x*Real.exp s)-h*Psi x+markedDerivativeError P g p (x*Real.exp s))) ∧
    (∀ (gs : ℕ → ℕ) (xs : ℕ → ℝ),
      (∀ m, xs m ∈ Ioo (0:ℝ) xCritical) →
      Tendsto (fun m => (complexity (gs m) p:ℝ)) atTop atTop →
      Tendsto (fun m => (complexity (gs m) p:ℝ)*Psi (xs m)) atTop atTop →
      (∀ t : ℝ, Tendsto (fun m => centeredCoefficientCDF P (gs m) p (xs m) t)
        atTop (𝓝 (∫ z in Iic t, Real.exp (-z^2/2)/Real.sqrt (2*Real.pi)))) ∧
      (∀ u : ℝ, Tendsto (fun m => Real.log (centeredMGF P (gs m) p (xs m) u))
        atTop (𝓝 (u^2/2)))) := by
  exact WP.V5.Stage1.CoefficientCLT.coefficient_central_limit_proved P p hp

/-- The inverse, all positive Taylor coefficients, exact radius and entire zero product. -/
theorem inverse_cusp_positivity (P : PsiTheory) :
    PositiveConvolution.planarInverse P 0 = 0 ∧
    (∀ z : ℂ, ‖z‖ < xCritical → X (PositiveConvolution.planarInverse P z) = z) ∧
    (∀ k : ℕ, 1 ≤ k → 0 < realCoeff (PositiveConvolution.planarInverse P) k) ∧
    (∀ z : ℂ, ‖z‖ < xCritical →
      HasSum (fun k : ℕ => WP.coeff (PositiveConvolution.planarInverse P) k*z^k)
        (PositiveConvolution.planarInverse P z)) ∧
    (∀ R : ℝ, xCritical < R → ∃ z : ℂ, ‖z‖ < R ∧
      ¬Summable (fun k : ℕ => WP.coeff (PositiveConvolution.planarInverse P) k*z^k)) ∧
    (∃ β : ℕ → ℝ, (∀ n, 0 < β n) ∧ StrictMono β ∧ Tendsto β atTop atTop ∧
      (∀ z : ℂ, z ≠ 0 → (X z = 0 ↔ ∃ n : ℕ, z = (β n:ℂ))) ∧
      (∀ z : ℂ, HasProd (fun n : ℕ => 1-z/(β n:ℂ))
        (if z = 0 then 1 else X z/z))) ∧
    (∀ k : ℕ, 1 ≤ k →
      WP.coeff (PositiveConvolution.planarInverse P) k =
        (k:ℂ)⁻¹*WP.coeff (fun y : ℂ => if y = 0 then 1 else (y/X y)^k) (k-1)) ∧
    (∀ l : ℕ, ∀ z : ℂ, ‖z‖ < xCritical →
      AnalyticAt ℂ (fun w => WP.Analysis.kInverseCoeff l (PositiveConvolution.planarInverse P w)) z) := by
  exact WP.V5.Stage1.InverseCusp.inverse_cusp_positivity_proved P

/-- SP3 includes its two continuous zero-parameter values, independently of reparametrization. -/
theorem parameter_profile_zero_values :
    profileBParameter 0 = 1 ∧ profileCParameter 0 = 4*Real.pi^2 ∧
    Tendsto profileBParameter (𝓝[>] (0:ℝ)) (𝓝 1) ∧
    Tendsto profileCParameter (𝓝[>] (0:ℝ)) (𝓝 (4*Real.pi^2)) := by
  exact WP.V5.Stage1.EasyNumerical.parameter_profile_zero_values_proved

end WP.V5.Task2.HigherOrder
