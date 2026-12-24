import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGeometry
import Papers.WP.Proof.HigherOrder.ExtractionIndexRanges
import Papers.WP.Proof.HigherOrder.LocalComparison
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.PoissonGevreyFamilyStatements
import Papers.WP.Proof.Statements.QuantitativeCuspLocal

/-! Uniform coefficient estimates for the actual intersection family. -/

open Filter Set MeasureTheory
open scoped Topology

namespace WP

open HigherOrder
open V5.Task2.HigherOrder.Remaining
open AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)

theorem actual_extraction_large_indices (p : ℕ) (hp : 1 ≤ p) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
      ∀ g k : ℕ, H ≤ (complexity g p : ℝ) →
        (complexity g p : ℝ) ^ (1 / 4 : ℝ) ≤ (k : ℝ) →
        |realCoeff (iteratedDeriv p (Phi jointTheory g)) k / extractionQ g p k - 1| ≤
          C / (complexity g p : ℝ) :=
  WP.HigherOrder.extraction_large_indices jointTheory p hp

theorem actual_extraction_small_indices (p : ℕ) (hp : 1 ≤ p) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
      ∀ g k : ℕ, H ≤ (complexity g p : ℝ) →
        (k : ℝ) ≤ (complexity g p : ℝ) ^ (1 / 4 : ℝ) →
        |realCoeff (iteratedDeriv p (Phi jointTheory g)) k / extractionQ g p k - 1| ≤
          C / (complexity g p : ℝ) :=
  WP.HigherOrder.extraction_small_indices jointTheory p hp

theorem actual_local_comparison (p : ℕ) (hp : 1 ≤ p) :
    ∃ Kc : ℕ, ∃ A₀ C₀ C H : ℝ, 0 < A₀ ∧ 0 < C₀ ∧ 0 < C ∧ 0 < H ∧
      ∀ g k : ℕ, H ≤ (complexity g p : ℝ) → ∀ x ∈ Ioo (0 : ℝ) xCritical,
        (k : ℝ) = (complexity g p : ℝ)*Psi x →
        C₀*Real.log (complexity g p : ℝ) ≤ min (complexity g p : ℝ) (k : ℝ) →
        let T := Real.sqrt (A₀*Real.log (complexity g p : ℝ))
        T^2 = A₀*Real.log (complexity g p : ℝ) ∧
        ∃ M : ℂ → ℂ, IsLocalFiniteMarkedModel jointTheory g p k Kc x (16*T) M ∧
          ‖((Real.sqrt ((complexity g p : ℝ)*euler Psi x)*
              cuspMass jointTheory g p k x : ℝ) : ℂ) -
            ((2*Real.pi : ℝ) : ℂ)⁻¹*(∫ t : ℝ in Icc (-T) T, M (Complex.I*(t : ℂ)))‖ ≤
              C/(complexity g p : ℝ)^2 :=
  WP.HigherOrder.local_comparison jointTheory p hp

theorem actual_poisson_side_gevrey_one_family (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc x Q : ℂ → ℂ)
      (Z : ℂ × ℂ → ℂ) (R rsrc ν0 ηY Cfe Bfe Camp C B κ H : ℝ),
      MarkedGevreyOneFamily jointTheory p Ω L Cfe Bfe ∧
      OrdinaryOriginPhaseData p S Bc x Q Z R rsrc ∧
      0 < ν0 ∧ ν0 < R ∧ 0 < ηY ∧ ηY < y₀ ∧
      0 < Camp ∧ 0 < C ∧ 0 < B ∧ 0 < κ ∧ 0 < H ∧ κ*Bfe < 1/2 ∧
      (∀ s, AnalyticOnNhd ℂ (originMarkedAmplitude jointTheory p s Bc L) (Metric.ball 0 rsrc)) ∧
      (∀ s t, t ∈ Ico (0 : ℝ) rsrc →
        originMarkedAmplitude jointTheory p s Bc L (t : ℂ) =
          (extractionB p t*markedCoefficient jointTheory p s (inverseY t) : ℂ)) ∧
      (∀ s, AnalyticOnNhd ℂ (originPoissonAmplitude jointTheory p s Bc L Z)
        (Metric.ball 0 R ×ˢ Metric.ball 0 R)) ∧
      (∀ s v, v ∈ Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R →
        ‖originPoissonAmplitude jointTheory p s Bc L Z v‖ ≤ Camp*Bfe^s*(s.factorial : ℝ)) ∧
      (∀ ν ∈ Ioo (0 : ℝ) ν0,
        x (ν : ℂ) = (XR (densityY (2*ν)) : ℂ) ∧
        poissonLeadingAmplitude jointTheory p Bc L Z ν =
          (extractionB p (XR (densityY (2*ν)))*
            Real.sqrt (ν/euler Psi (XR (densityY (2*ν)))) : ℂ)) ∧
      poissonLeadingAmplitude jointTheory p Bc L Z 0 = 1 ∧
      (∀ ν : ℂ, ‖ν‖ < ν0 → 1/2 ≤ ‖poissonLeadingAmplitude jointTheory p Bc L Z ν‖) ∧
      let f := fun s => originPoissonAmplitude jointTheory p s Bc L Z
      (∀ j ν, ‖ν‖ < ν0 → normalizedPoissonFamilyCoefficient f j ν =
        (poissonLeadingAmplitude jointTheory p Bc L Z ν)⁻¹*
          ∑ s ∈ Finset.range (j+1), poissonCentralAmplitude (f s) (j-s) ν) ∧
      (∀ j, AnalyticOnNhd ℂ (normalizedPoissonFamilyCoefficient f j) (Metric.ball 0 ν0)) ∧
      (∀ j ν, ‖ν‖ < ν0 →
        ‖normalizedPoissonFamilyCoefficient f j ν‖ ≤ C*B^j*(j.factorial : ℝ)) ∧
      (∀ j, normalizedPoissonFamilyCoefficient f j 0 = (markedCoefficient jointTheory p j 0 : ℂ)) ∧
      (∀ z : ℂ, ‖z‖ < ηY → ‖originPoissonParameter S z‖ < ν0) ∧
      (∀ j, AnalyticOnNhd ℂ (originExtractedCoefficientFamily jointTheory p S Bc L Z j)
        (Metric.ball 0 ηY)) ∧
      (∀ j z, ‖z‖ < ηY →
        ‖originExtractedCoefficientFamily jointTheory p S Bc L Z j z‖ ≤ C*B^j*(j.factorial : ℝ)) ∧
      (∀ j, originExtractedCoefficientFamily jointTheory p S Bc L Z j 0 =
        (markedCoefficient jointTheory p j 0 : ℂ)) ∧
      (∀ Y ∈ Icc (0 : ℝ) ηY, originPoissonParameter S Y = (density Y/2 : ℂ)) ∧
      (∀ h : ℝ, H ≤ h → Bfe*((⌊κ*h⌋₊ : ℝ)+1)/h < 1/2 ∧
        ∀ k K : ℕ, (k : ℝ)/h ≤ ν0 → K < ⌊κ*h⌋₊ → (K : ℝ) ≤ h/2 →
        ‖poissonFamilyOperator f ⌊κ*h⌋₊ h k /
            poissonLeadingAmplitude jointTheory p Bc L Z ((k : ℝ)/h)-
          ∑ j ∈ Finset.range (K+1), (h : ℂ)⁻¹^j*
            normalizedPoissonFamilyCoefficient f j ((k : ℝ)/h)‖ ≤
              C*B^(K+1)*((K+1).factorial : ℝ)/h^(K+1)) ∧
      (∀ s (h : ℂ) (k : ℕ), h ≠ 0 → ‖(k : ℂ)/h‖ < R →
        WP.coeff (fun z => Complex.exp (h*S z)*originMarkedAmplitude jointTheory p s Bc L z) k =
          Complex.exp (h*(S (x ((k : ℂ)/h))-(k : ℂ)/h+
            (k : ℂ)/h*Complex.log (Q ((k : ℂ)/h))))*
          WP.coeff (fun u => Complex.exp (h*u)*f s (u,(k : ℂ)/h)) k) :=
  WP.V5.Task2.HigherOrder.Remaining.poisson_side_gevrey_one_family jointTheory p hp

theorem actual_quantitative_cusp_local (p : ℕ) (hp : 1 ≤ p) :
    ∃ C κ M₀ : ℝ, 0 < C ∧ 0 < κ ∧ 0 < M₀ ∧
    ∀ g : ℕ, ∀ x ∈ Set.Ioo 0 xCritical,
      let h : ℝ := complexity g p
      let μ := h*Psi x
      let σ := Real.sqrt (h*euler Psi x)
      M₀ ≤ min h μ → ∀ k : ℤ,
        |σ*(if 0 ≤ k then cuspMass jointTheory g p k.toNat x else 0) -
          Real.exp (-((k : ℝ)-μ)^2/(2*σ^2))/Real.sqrt (2*Real.pi)| ≤
          C*Real.rpow (min h μ) (-κ) :=
  WP.quantitative_cusp_local jointTheory p hp

end WP
