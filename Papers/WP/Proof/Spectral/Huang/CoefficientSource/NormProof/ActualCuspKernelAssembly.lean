import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.ActualCuspPolynomialityFromKernels
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.SeparatingCuspPolynomial

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.NormalBorderedRetained
open WP WP.External RetainedProof ZeroCuspTransfer
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open Polynomial

/-- The two local fixed-order volume facts required for original cusp
polynomiality. The separating and retained-carrier kernels use the same
shifted local coefficients. The finite original WP integrals are handled by
interpolation of their actual node values. -/
theorem sourceCuspPolynomiality_of_shifted_and_nonseparating {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (Bsrc : SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (hNonsep : ∀ j : ℕ, 1 ≤ j → ∀ x : ℝ, 0 < x → ∃ q : Polynomial ℝ,
      q.natDegree ≤ j ∧ ∀ n : ℕ, q.eval (n : ℝ) = nonseparatingVolumeCoefficient G n j x)
    (hShifted : ∀ (H₀ δ a k j : ℕ) (x : Fin k → ℝ),
      1 ≤ k → 1 ≤ δ → 2 * H₀ + a = δ + k → (∀ i, 0 ≤ x i) →
      ∃ q : Polynomial ℝ, q.natDegree ≤ j ∧ ∀ n : ℕ, a ≤ n →
        q.eval (n : ℝ) = localShiftedCoefficient G n H₀ δ (n - a) k x j) :
    SourceCuspPolynomiality G H A Bsrc Wsrc Dsrc := by
  refine sourceCuspPolynomiality_of_kernel_coefficients G H A Bsrc Wsrc Dsrc ?_ hShifted
  intro j hj x hx
  obtain ⟨N, hN, hNe⟩ := hNonsep j hj x hx
  obtain ⟨S, hS, hSe⟩ := separatingKernelCoefficient_cusp_polynomial_of_shifted G j j x hx.le hShifted
  refine ⟨N + S, natDegree_add_le_of_degree_le (hN.trans (by omega)) hS, ?_⟩
  intro n
  rw [eval_add, hNe, hSe, simpleVolumeCoefficient]

end WP.V5.Spectral.NormalBorderedRetained
