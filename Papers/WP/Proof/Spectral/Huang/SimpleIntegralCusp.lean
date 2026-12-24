import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.CuspPolynomialIntegration
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.SeparatingCuspPolynomial
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.LocalShiftedCuspPolynomial
import Papers.WP.Proof.Spectral.Huang.Simple.SimpleOrbitalUniform

/-! Polynomiality in the cusp parameter for the integrated simple kernel. -/
noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External CoefficientComposite LeadingPantsVolumeProof
open Polynomial MeasureTheory Set

/-- At every positive order, the simple orbital coefficient depends polynomially
on the number of cusps, with no restriction on the support of the test. -/
theorem simple_integral_cusp_polynomial {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (j : ℕ) (hj : 1 ≤ j) {f : ℝ → ℝ} {T B : ℝ} (hf : HuangTest f T B) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ j + 1 ∧
      ∀ n : ℕ, q.eval (n : ℝ) = actualSimpleCoefficient G n j j f := by
  apply integral_cusp_polynomial_of_node_integrability (volume.restrict (Ioi 0)) (j + 1)
    (fun n => repetitionSeries f (simpleVolumeCoefficient G n j j))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx₀ : 0 ≤ x := (show 0 < x from hx).le
    obtain ⟨N, hN, hNe⟩ := nonseparatingVolumeCoefficient_cusp_polynomial G j x hx₀
    obtain ⟨S, hS, hSe⟩ := separatingKernelCoefficient_cusp_polynomial_of_shifted G j j x hx₀
      (fun H₀ δ a k r y hk _ hd hy =>
        localShiftedCoefficient_cusp_polynomial G H₀ δ a k r y hk hd hy)
    have hdeg : (N + S).natDegree ≤ j + 1 :=
      natDegree_add_le_of_degree_le (hN.trans (by omega)) hS
    refine ⟨C (repetitionSeries f (fun _ => 1) x) * (N + S),
      natDegree_mul_le.trans (by simpa only [natDegree_C, zero_add] using hdeg), ?_⟩
    intro n
    rw [eval_mul, eval_C, eval_add, hNe, hSe]
    simp only [simpleVolumeCoefficient, repetitionSeries, repetitionTerm, mul_one, tsum_mul_right]
  · intro n _
    exact actual_simple_coefficient_integrable P G n j j hj f T B hf

end WP.V5.Spectral.RetainedProof
