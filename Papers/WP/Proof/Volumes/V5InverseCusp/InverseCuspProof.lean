import Papers.WP.Proof.Volumes.V5InverseCusp.InverseCoreProof
import Papers.WP.Proof.Volumes.V5InverseCusp.ExactInverseRadius
import Papers.WP.Proof.Volumes.V5InverseCusp.ActualXZeroProduct
import Papers.WP.Proof.Volumes.V5InverseCusp.ActualLagrangeFormula

/-! Complete literal inverse-cusp compound, conditional only on two separately
registered mature classical inputs. Exact radius and every actual-X/inverse
application are proved, with all original quantifiers unchanged. -/
noncomputable section
namespace WP.V5.Stage1.InverseCusp
open WP WP.Analysis Set Filter
open scoped Topology

theorem inverse_cusp_positivity_proved (P : PsiTheory) :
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
  obtain ⟨hzero,hinverse,hpositive,hseries,hkernels⟩ :=
    WP.V5.Stage1.EasyNumerical.inverse_cusp_core_proved P
  exact ⟨hzero,hinverse,hpositive,hseries,exact_inverse_radius P,
    actual_X_zero_product,actual_lagrange_formula P,hkernels⟩


end WP.V5.Stage1.InverseCusp

#print axioms WP.V5.Stage1.InverseCusp.inverse_cusp_positivity_proved
