import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGeometry
import Papers.WP.Proof.Statements.V5.HigherOrder.NumericalStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.GevreyOneStatements
import Papers.WP.Proof.Statements.SharpExtraction
import Papers.WP.Proof.Statements.V5.Foundations.StringAndKdV
import Papers.WP.Proof.Statements.V5.Foundations.WalkStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.EndpointStatements
import Papers.WP.Proof.V5.ShortCurves.AuxiliaryStatements

/-! Extraction and short-curve estimates on the realized intersection theory. -/

open Set Filter MeasureTheory Asymptotics
open scoped _root_.Topology
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_coefficient_central_limit :
    ∀ (p : ℕ) (_hp : 1 ≤ p),
    (∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      (∀ x ∈ Ioo (0:ℝ) xCritical, |markedDerivativeError jointTheory g p x| ≤ C*Psi x) ∧
      (∀ x ∈ Ioo (0:ℝ) xCritical, ∀ u : ℝ,
        let h : ℝ := complexity g p
        let σ := Real.sqrt (h*euler Psi x)
        x*Real.exp (u/σ) ∈ Ioo (0:ℝ) xCritical →
        Real.log (centeredMGF jointTheory g p x u) =
          ∫ s in (0:ℝ)..(u/σ),
            h*Psi (x*Real.exp s)-h*Psi x+markedDerivativeError jointTheory g p (x*Real.exp s))) ∧
    (∀ (gs : ℕ → ℕ) (xs : ℕ → ℝ),
      (∀ m, xs m ∈ Ioo (0:ℝ) xCritical) →
      Tendsto (fun m => (complexity (gs m) p:ℝ)) atTop atTop →
      Tendsto (fun m => (complexity (gs m) p:ℝ)*Psi (xs m)) atTop atTop →
      (∀ t : ℝ, Tendsto (fun m => centeredCoefficientCDF jointTheory (gs m) p (xs m) t)
        atTop (𝓝 (∫ z in Iic t, Real.exp (-z^2/2)/Real.sqrt (2*Real.pi)))) ∧
      (∀ u : ℝ, Tendsto (fun m => Real.log (centeredMGF jointTheory (gs m) p (xs m) u))
        atTop (𝓝 (u^2/2)))) :=
  WP.V5.Task2.HigherOrder.coefficient_central_limit jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_inverse_cusp_positivity :
    PositiveConvolution.planarInverse jointTheory 0 = 0 ∧
    (∀ z : ℂ, ‖z‖ < xCritical → X (PositiveConvolution.planarInverse jointTheory z) = z) ∧
    (∀ k : ℕ, 1 ≤ k → 0 < realCoeff (PositiveConvolution.planarInverse jointTheory) k) ∧
    (∀ z : ℂ, ‖z‖ < xCritical →
      HasSum (fun k : ℕ => WP.coeff (PositiveConvolution.planarInverse jointTheory) k*z^k)
        (PositiveConvolution.planarInverse jointTheory z)) ∧
    (∀ R : ℝ, xCritical < R → ∃ z : ℂ, ‖z‖ < R ∧
      ¬Summable (fun k : ℕ => WP.coeff (PositiveConvolution.planarInverse jointTheory) k*z^k)) ∧
    (∃ β : ℕ → ℝ, (∀ n, 0 < β n) ∧ StrictMono β ∧ Tendsto β atTop atTop ∧
      (∀ z : ℂ, z ≠ 0 → (X z = 0 ↔ ∃ n : ℕ, z = (β n:ℂ))) ∧
      (∀ z : ℂ, HasProd (fun n : ℕ => 1-z/(β n:ℂ))
        (if z = 0 then 1 else X z/z))) ∧
    (∀ k : ℕ, 1 ≤ k →
      WP.coeff (PositiveConvolution.planarInverse jointTheory) k =
        (k:ℂ)⁻¹*WP.coeff (fun y : ℂ => if y = 0 then 1 else (y/X y)^k) (k-1)) ∧
    (∀ l : ℕ, ∀ z : ℂ, ‖z‖ < xCritical →
      AnalyticAt ℂ (fun w => WP.Analysis.kInverseCoeff l
        (PositiveConvolution.planarInverse jointTheory w)) z) :=
  WP.V5.Task2.HigherOrder.inverse_cusp_positivity jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_volume_coefficient_identity :
    ∀ (g n : ℕ) (_hg : 2 ≤ g) (_hn : 1 ≤ n),
    realCoeff (iteratedDeriv 1 (Phi jointTheory g)) (n-1) =
      volumeModel jointTheory g n/((2*Real.pi^2)^(dimension g n)*((n-1).factorial:ℝ)) ∧
    realCoeff (iteratedDeriv 3 (Phi jointTheory (g-1))) (n-1) =
      volumeModel jointTheory (g-1) (n+2)/((2*Real.pi^2)^(dimension (g-1)
        (n+2))*((n-1).factorial:ℝ)) :=
  WP.V5.Task2.HigherOrder.volume_coefficient_identity jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_first_extracted_complete :
    ∀ (p : ℕ) (_hp : 1 ≤ p),
    (∀ Y ∈ Ioo (0:ℝ) y₀,
      extractedCoefficient jointTheory p 1 Y = markedCoefficient jointTheory p 1 Y -
      (((euler^[2]) (fun t => Real.log (extractionB p t))) (XR Y) +
        ((euler (fun t => Real.log (extractionB p t))) (XR Y))^2)/(2*euler Psi (XR Y)) +
      (euler (fun t => Real.log (extractionB p t))) (XR Y)*((euler^[2]) Psi) (XR Y)/
        (2*(euler Psi (XR Y))^2) +
      ((euler^[3]) Psi) (XR Y)/(8*(euler Psi (XR Y))^2) -
      5*(((euler^[2]) Psi) (XR Y))^2/(24*(euler Psi (XR Y))^3)+1/(12*Psi (XR Y))) ∧
    (∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A 0 = (extractedCoefficient jointTheory p 1 0:ℂ) ∧
      ∀ᶠ Y : ℝ in 𝓝[>] (0:ℝ), A (Y:ℂ) = (rawExtractedCoefficient jointTheory p 1 Y:ℂ)) ∧
    (∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ g k : ℕ, H ≤ (complexity g p:ℝ) →
      |realCoeff (iteratedDeriv p (Phi jointTheory g)) k/extractionQ g p k-
        (1+extractedCoefficient jointTheory p 1 (densityY (2*(k:ℝ)/(complexity g p:ℝ)))/
          (complexity g p:ℝ))| ≤ C/(complexity g p:ℝ)^2) :=
  WP.V5.Task2.HigherOrder.first_extracted_complete jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_real_mgf_error :
    ∀ (p : ℕ) (_hp : 1 ≤ p),
    ∃ c C M₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < M₀ ∧
    ∀ g : ℕ, Stable g p → ∀ x ∈ Ioo (0:ℝ) xCritical,
      let h : ℝ := complexity g p
      let μ := h*Psi x
      let σ := Real.sqrt (h*euler Psi x)
      let M := min h μ
      M₀ ≤ M → ∀ u : ℝ, |u| ≤ c*Real.sqrt M →
        Summable (fun k : ℕ => cuspMass jointTheory g p k x*Real.exp (u*((k:ℝ)-μ)/σ)) ∧
        |Real.log (centeredMGF jointTheory g p x u)-u^2/2| ≤ C/Real.sqrt M*(|u|+|u|^3) :=
  WP.V5.Task2.HigherOrder.real_mgf_error jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_integrated_characteristic_tail :
    ∀ (p : ℕ) (_hp : 1 ≤ p),
    ∃ c₀ c₁ C M₀ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < C ∧ 0 < M₀ ∧
    ∀ g : ℕ, Stable g p → ∀ x ∈ Ioo (0:ℝ) xCritical,
      let h : ℝ := complexity g p
      let μ := h*Psi x
      let σ := Real.sqrt (h*euler Psi x)
      let M := min h μ
      M₀ ≤ M → ∀ T : ℝ, 1 ≤ T → T ≤ c₁*Real.sqrt M →
      (∫ t in {t : ℝ | T < |t| ∧ |t| ≤ Real.pi*σ},
        ‖markedPGF jointTheory g p x (Complex.exp ((t/σ:ℝ)*Complex.I))‖) ≤
          C*Real.exp (-c₀*T^2)+C*Real.exp (-c₀*h) :=
  WP.V5.Task2.HigherOrder.integrated_characteristic_tail jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_volume_ratio_power_illustration :
    ∃ κ C H : ℝ, 0 < κ ∧ 0 < C ∧ 0 < H ∧
    ∀ g n : ℕ, 2 ≤ g → 2 ≤ n →
      let h : ℝ := 2*(g:ℝ)-1
      let k : ℝ := n-1
      let M := min h k
      let Y := densityY (2*k/h)
      H ≤ M →
        |volumeB jointTheory g n/(Real.pi^2/(2*r Y))-1| ≤ C*Real.rpow M (-κ) ∧
        |volumeC jointTheory g n/(Real.pi^2*k/((g:ℝ)*XR Y))-1| ≤ C*Real.rpow M (-κ) :=
  WP.V5.Task2.HigherOrder.volume_ratio_power_illustration jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_canonical_expansion :
    ∀ (p : ℕ) (_hp : 1 ≤ p),
    ∃ C B c H : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < H ∧
      GevreyOneExtension (extractedCoefficient jointTheory p) C B ∧
      (∀ j, extractedCoefficient jointTheory p j 0 = markedCoefficient jointTheory p j 0) ∧
      (∀ g k K : ℕ, H ≤ (complexity g p : ℝ) →
        (K : ℝ) ≤ c*(complexity g p : ℝ) →
        let Y := densityY (2*(k : ℝ)/(complexity g p : ℝ))
        |realCoeff (iteratedDeriv p (Phi jointTheory g)) k/extractionQ g p k -
          ∑ j ∈ Finset.range (K+1), extractedCoefficient jointTheory p j Y/(complexity g p : ℝ)^j| ≤
            C*B^(K+1)*((K+1).factorial : ℝ)/(complexity g p : ℝ)^(K+1)) ∧
      (∃ c' a C' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a ∧ 0 < C' ∧
        ∀ g k : ℕ, H ≤ (complexity g p : ℝ) →
          let Y := densityY (2*(k : ℝ)/(complexity g p : ℝ))
          |realCoeff (iteratedDeriv p (Phi jointTheory g)) k/extractionQ g p k -
            ∑ j ∈ Finset.range (⌊c'*(complexity g p : ℝ)⌋₊+1),
              extractedCoefficient jointTheory p j Y/(complexity g p : ℝ)^j| ≤
                C'*Real.exp (-a*(complexity g p : ℝ))) :=
  WP.V5.Task2.HigherOrder.canonical_expansion jointTheory

end WP.V5.Task2.HigherOrder

namespace WP

theorem actual_sharp_extraction :
    ∀ (p : ℕ) (_hp : 1 ≤ p),
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ k : ℕ,
      |realCoeff (iteratedDeriv p (Phi jointTheory g)) k / extractionQ g p k-1| ≤
        C/complexity g p :=
  WP.sharp_extraction jointTheory

end WP

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_unmarked_first_correction :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |volumeModel jointTheory g 0/leadingVolume g 0-
        (1+(7/12-17/(6*Real.pi^2))/(g:ℝ))| ≤ C/(g:ℝ)^2 :=
  WP.V5.Task2.HigherOrder.unmarked_first_correction jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.Foundations

theorem actual_finite_shifted_string_flow :
    ∀ (g n : ℕ) (_hs : Stable g n),
    AnalyticOnNhd ℝ (fun Y => shifted jointTheory g (List.replicate n 0) Y) (Ico (0:ℝ) y₀) ∧
    shifted jointTheory g (List.replicate n 0) 0 = markedF jointTheory g n 0 ∧
    (∀ Y ∈ Ico (0:ℝ) y₀,
      HasDerivAt (fun t => shifted jointTheory g (List.replicate n 0) t)
        (a Y*shifted jointTheory g (List.replicate (n+1) 0) Y) Y ∧
      shifted jointTheory g (List.replicate n 0) Y = markedF jointTheory g n (XR Y)) :=
  WP.V5.Task2.Foundations.finite_shifted_string_flow jointTheory

end WP.V5.Task2.Foundations

namespace WP.V5.Task2.Foundations
open WP.Comparison

theorem actual_positive_pivot_probability_kernel :
    ∀ (Y : ℝ)
    (_hY : Y ∈ Icc 0 y₀) (x : ComparisonState) (_hx : ¬ x.terminal)
    (_hp : 0 < x.pivot),
    linearMass Y x = 1 ∧ (∑ i, linearProbability Y x i) = 1 ∧
      (∀ i, 0 ≤ linearProbability Y x i) ∧
      (∑ i, linearProbability Y x i *
        ratio jointTheory (x.linearChild i).genus (x.linearChild i).degrees Y) ≤
          ratio jointTheory x.genus x.degrees Y :=
  WP.V5.Task2.Foundations.positive_pivot_probability_kernel jointTheory

end WP.V5.Task2.Foundations

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_fixed_order_marked :
    ∀ (p : ℕ) (_hp : 1 ≤ p) (K : ℕ),
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
      (∀ g : ℕ, H ≤ (complexity g p : ℝ) → ∀ Y ∈ Ico (0:ℝ) y₀,
        |Real.pi*markedF jointTheory g p (XR Y)/markedModel g p Y-
          ∑ j ∈ Finset.range (K+1), markedCoefficient jointTheory p j Y/(complexity g p : ℝ)^j| ≤
          C/(complexity g p : ℝ)^(K+1) ∧
        |Real.log (Real.pi*markedF jointTheory g p (XR Y)/markedModel g p Y)-
          ∑ j ∈ Finset.range (K+1), logarithmicMarkedCoefficient jointTheory p j Y/
            (complexity g p : ℝ)^j| ≤ C/(complexity g p : ℝ)^(K+1)) ∧
      (∃ (Ω : Set ℂ) (aC LC : ℕ → ℂ → ℂ), IsOpen Ω ∧
        (∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ω) ∧
        (∀ j : ℕ, j ≤ K → AnalyticOnNhd ℂ (aC j) Ω ∧ AnalyticOnNhd ℂ (LC j) Ω) ∧
        (∀ j : ℕ, j ≤ K → ∀ Y ∈ Icc (0:ℝ) y₀,
          aC j Y = (logarithmicMarkedCoefficient jointTheory p j Y : ℂ) ∧
          LC j Y = (markedCoefficient jointTheory p j Y : ℂ)) ∧
        (∀ j : ℕ, j ≤ K → ∀ z ∈ Ω, ‖aC j z‖+‖LC j z‖ ≤ C)) :=
  WP.V5.Task2.HigherOrder.fixed_order_marked jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_full_marked_expansion :
    ∀ (p : ℕ) (_hp : 1 ≤ p),
    ∃ C B c H : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < H ∧
      GevreyOneExtensionPair (logarithmicMarkedCoefficient jointTheory p)
        (markedCoefficient jointTheory p) C B ∧
      (∀ g K : ℕ, H ≤ (complexity g p : ℝ) →
        (K : ℝ) ≤ c*(complexity g p : ℝ) → ∀ Y ∈ Ico (0 : ℝ) y₀,
        |Real.pi*markedF jointTheory g p (XR Y)/markedModel g p Y -
          ∑ j ∈ Finset.range (K+1), markedCoefficient jointTheory p j Y/(complexity g p : ℝ)^j| ≤
            C*B^(K+1)*((K+1).factorial : ℝ)/(complexity g p : ℝ)^(K+1)) ∧
      (∀ g K : ℕ, H ≤ (complexity g p : ℝ) →
        (K : ℝ) ≤ c*(complexity g p : ℝ) → ∀ Y ∈ Ico (0 : ℝ) y₀,
        |Real.log (Real.pi*markedF jointTheory g p (XR Y)/markedModel g p Y) -
          ∑ j ∈ Finset.range (K+1), logarithmicMarkedCoefficient jointTheory p j
            Y/(complexity g p : ℝ)^j| ≤
            C*B^(K+1)*((K+1).factorial : ℝ)/(complexity g p : ℝ)^(K+1)) ∧
      (∃ c' a C' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a ∧ 0 < C' ∧
        ∀ g : ℕ, H ≤ (complexity g p : ℝ) → ∀ Y ∈ Ico (0 : ℝ) y₀,
          |Real.pi*markedF jointTheory g p (XR Y)/markedModel g p Y -
            ∑ j ∈ Finset.range (⌊c'*(complexity g p : ℝ)⌋₊+1),
              markedCoefficient jointTheory p j Y/(complexity g p : ℝ)^j| ≤
                C'*Real.exp (-a*(complexity g p : ℝ))) :=
  WP.V5.Task2.HigherOrder.full_marked_expansion jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.ShortCurves

theorem actual_separating_volume_sum_full :
    (∀ g n : ℕ, 2 ≤ g →
      WP.RandomGeometry.primitiveSeparatingVolumeSum jointTheory g n =
        (2 * Real.pi ^ 2)⁻¹ *
          (WP.realCoeff (WP.RandomGeometry.primitiveSeparatingSeries jointTheory g) n /
            WP.realCoeff (WP.Phi jointTheory g) n)) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ G₀ : ℕ,
      ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ,
        WP.RandomGeometry.primitiveSeparatingVolumeSum jointTheory g n ≤ C₂ / g ∧
        (2 ≤ n →
          let x := WP.RandomGeometry.primitiveSaddleX g n
          let Y := WP.inverseY x
          let B := (n : ℝ) * WP.a Y * WP.r Y ^ 2 / (x * (g : ℝ) ^ 2)
          WP.RandomGeometry.primitiveSeparatingVolumeSum jointTheory g n =
            ((n : ℝ) / ((2 * Real.pi ^ 2) * x)) *
              ((WP.RandomGeometry.primitiveSeparatingSeries jointTheory g (x : ℂ)).re /
                WP.markedF jointTheory g 1 x) *
              (tiltedCoefficientMass (WP.RandomGeometry.primitiveSeparatingSeries
                jointTheory g) n x /
                tiltedCoefficientMass (iteratedDeriv 1 (WP.Phi jointTheory g)) (n - 1) x) ∧
          WP.RandomGeometry.primitiveSeparatingVolumeSum jointTheory g n ≤ C₁ * B ∧
          C₁ * B ≤ C₂ / g)) :=
  WP.V5.Task2.ShortCurves.separating_volume_sum_full jointTheory

end WP.V5.Task2.ShortCurves

namespace WP.V5.Task2.ShortCurves

theorem actual_tight_coefficient_identities :
    ∀ (g : ℕ) (_hg : 2 ≤ g)
    (f : ℂ → ℂ) (_hf : AnalyticOnNhd ℂ f (Metric.ball 0 WP.xCritical))
    (_hc : ∀ j, 0 ≤ WP.realCoeff f j ∧ (WP.coeff f j).im = 0)
    (x : ℝ) (_hx : x ∈ Ioo (0 : ℝ) WP.xCritical) (_hfx : 0 < (f (x : ℂ)).re),
    (∀ n : ℕ, 1 ≤ n →
      WP.realCoeff f n / WP.realCoeff (WP.Phi jointTheory g) n =
        ((n : ℝ) / x) * ((f (x : ℂ)).re / WP.markedF jointTheory g 1 x) *
          (tiltedCoefficientMass f n x /
            tiltedCoefficientMass (iteratedDeriv 1 (WP.Phi jointTheory g)) (n - 1) x)) ∧
    (∀ n : ℕ,
      WP.realCoeff f n / WP.realCoeff (WP.Phi jointTheory g) n =
        ((f (x : ℂ)).re / WP.markedF jointTheory g 0 x) *
          (tiltedCoefficientMass f n x / tiltedCoefficientMass (WP.Phi jointTheory g) n x)) :=
  WP.V5.Task2.ShortCurves.tight_coefficient_identities jointTheory

end WP.V5.Task2.ShortCurves

namespace WP.V5.Task2.ShortCurves

theorem actual_marked_gamma_all_stable :
    ∀ (p : ℕ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g : ℕ, WP.Stable g p →
      ∀ Y ∈ Ico (0 : ℝ) WP.y₀,
        c * markedGammaScale g p Y ≤ WP.markedF jointTheory g p (WP.XR Y) ∧
        WP.markedF jointTheory g p (WP.XR Y) ≤ C * markedGammaScale g p Y :=
  WP.V5.Task2.ShortCurves.marked_gamma_all_stable jointTheory

end WP.V5.Task2.ShortCurves
