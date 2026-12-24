import Mathlib
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.PoissonGevreyFamilyDefinitions
import Papers.WP.Proof.HigherOrder.V5PoissonFamilyComplete
import VersoBlueprint.Attribute
import Papers.WP.Proof.Statements.V5.HigherOrder.GevreyOneStatements
import Papers.WP.Proof.HigherOrder.OriginPoissonParameterFamily

/-! The source CG11 family uses the actual canonical marked coefficients,
actual planar inverse and finite Poisson operators. Ordinary analytic phase
coordinates are separated from every G1 bound. The producer below assumes
none of the paper-new marked/amplitude/coefficient/remainder estimates. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.Task2.HigherOrder.Remaining
open WP WP.HigherOrder

/-- CG11's finite sum is the Poisson-side candidate, before its later overlap
identification with the Gaussian A family. One producer supplies the marked
G1 family, phase maps, actual amplitudes, common coefficient norms and the
linear-order finite-model error. Temporary Task2 admission. -/
theorem poisson_side_gevrey_one_family (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc x Q : ℂ → ℂ)
      (Z : ℂ × ℂ → ℂ) (R rsrc ν0 ηY Cfe Bfe Camp C B κ H : ℝ),
      MarkedGevreyOneFamily P p Ω L Cfe Bfe ∧
      OrdinaryOriginPhaseData p S Bc x Q Z R rsrc ∧
      0 < ν0 ∧ ν0 < R ∧ 0 < ηY ∧ ηY < y₀ ∧
      0 < Camp ∧ 0 < C ∧ 0 < B ∧ 0 < κ ∧ 0 < H ∧ κ*Bfe < 1/2 ∧
      (∀ s, AnalyticOnNhd ℂ (originMarkedAmplitude P p s Bc L) (Metric.ball 0 rsrc)) ∧
      (∀ s t, t ∈ Ico (0 : ℝ) rsrc →
        originMarkedAmplitude P p s Bc L (t : ℂ) =
          (extractionB p t*markedCoefficient P p s (inverseY t) : ℂ)) ∧
      (∀ s, AnalyticOnNhd ℂ (originPoissonAmplitude P p s Bc L Z)
        (Metric.ball 0 R ×ˢ Metric.ball 0 R)) ∧
      (∀ s v, v ∈ Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R →
        ‖originPoissonAmplitude P p s Bc L Z v‖ ≤ Camp*Bfe^s*(s.factorial : ℝ)) ∧
      (∀ ν ∈ Ioo (0 : ℝ) ν0,
        x (ν : ℂ) = (XR (densityY (2*ν)) : ℂ) ∧
        poissonLeadingAmplitude P p Bc L Z ν =
          (extractionB p (XR (densityY (2*ν)))*
            Real.sqrt (ν/euler Psi (XR (densityY (2*ν)))) : ℂ)) ∧
      poissonLeadingAmplitude P p Bc L Z 0 = 1 ∧
      (∀ ν : ℂ, ‖ν‖ < ν0 → 1/2 ≤ ‖poissonLeadingAmplitude P p Bc L Z ν‖) ∧
      let f := fun s => originPoissonAmplitude P p s Bc L Z
      (∀ j ν, ‖ν‖ < ν0 → normalizedPoissonFamilyCoefficient f j ν =
        (poissonLeadingAmplitude P p Bc L Z ν)⁻¹*
          ∑ s ∈ Finset.range (j+1), poissonCentralAmplitude (f s) (j-s) ν) ∧
      (∀ j, AnalyticOnNhd ℂ (normalizedPoissonFamilyCoefficient f j) (Metric.ball 0 ν0)) ∧
      (∀ j ν, ‖ν‖ < ν0 →
        ‖normalizedPoissonFamilyCoefficient f j ν‖ ≤ C*B^j*(j.factorial : ℝ)) ∧
      (∀ j, normalizedPoissonFamilyCoefficient f j 0 = (markedCoefficient P p j 0 : ℂ)) ∧
      (∀ z : ℂ, ‖z‖ < ηY → ‖originPoissonParameter S z‖ < ν0) ∧
      (∀ j, AnalyticOnNhd ℂ (originExtractedCoefficientFamily P p S Bc L Z j)
        (Metric.ball 0 ηY)) ∧
      (∀ j z, ‖z‖ < ηY →
        ‖originExtractedCoefficientFamily P p S Bc L Z j z‖ ≤ C*B^j*(j.factorial : ℝ)) ∧
      (∀ j, originExtractedCoefficientFamily P p S Bc L Z j 0 =
        (markedCoefficient P p j 0 : ℂ)) ∧
      (∀ Y ∈ Icc (0 : ℝ) ηY, originPoissonParameter S Y = (density Y/2 : ℂ)) ∧
      (∀ h : ℝ, H ≤ h → Bfe*((⌊κ*h⌋₊ : ℝ)+1)/h < 1/2 ∧
        ∀ k K : ℕ, (k : ℝ)/h ≤ ν0 → K < ⌊κ*h⌋₊ → (K : ℝ) ≤ h/2 →
        ‖poissonFamilyOperator f ⌊κ*h⌋₊ h k/poissonLeadingAmplitude P p Bc L Z ((k : ℝ)/h)-
          ∑ j ∈ Finset.range (K+1), (h : ℂ)⁻¹^j*
            normalizedPoissonFamilyCoefficient f j ((k : ℝ)/h)‖ ≤
              C*B^(K+1)*((K+1).factorial : ℝ)/h^(K+1)) ∧
      (∀ s (h : ℂ) (k : ℕ), h ≠ 0 → ‖(k : ℂ)/h‖ < R →
        WP.coeff (fun z => Complex.exp (h*S z)*originMarkedAmplitude P p s Bc L z) k =
          Complex.exp (h*(S (x ((k : ℂ)/h))-(k : ℂ)/h+
            (k : ℂ)/h*Complex.log (Q ((k : ℂ)/h))))*
          WP.coeff (fun u => Complex.exp (h*u)*f s (u,(k : ℂ)/h)) k) := by
  exact WP.HigherOrder.V5.poisson_side_gevrey_one_family_proved P p hp

end WP.V5.Task2.HigherOrder.Remaining
