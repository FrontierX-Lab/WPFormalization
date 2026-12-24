import Papers.WP.Proof.Spectral.Huang.Polynomial.ActualCanonicalBridge

/-! Source-facing consequences use the independently defined actual coefficient
family and existential constants. Classical choices stay inside the proofs;
no admitted choice is used to define the statement's mathematical objects. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.SourceAssociations
open WP.External Polynomial CriticalCountProof

theorem actual_original_expansion {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) :
    ∃ C : ℕ, 8 ≤ C ∧ OriginalOrbitalExpansion G H (actualLimitCoefficients G H) C := by
  exact ⟨originalExpansionConstant G H A, (originalExpansionConstant_spec G H A).1,
    actualLimitCoefficients_original_expansion G H A⟩

theorem actual_coefficient_norm {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump) :
    ∃ C₀ D₀ : ℕ, 1 ≤ C₀ ∧ 1 ≤ D₀ ∧
      ∀ (i Q n : ℕ) (p : Polynomial ℝ), 2 ≤ i → 1 ≤ Q → 1 ≤ n →
        (Polynomial.X * p).natDegree ≤ Q →
        |huangCanonicalCoefficients G H A (i - 1) n
          (huangPolynomialTest b (Polynomial.X * p))| ≤
          (n + 1 : ℝ) ^ i * (((C₀ * (Q + i) : ℕ) : ℝ) ^ (D₀ * i)) *
            huangPolynomialNorm b p := by
  obtain ⟨C₀,D₀,hC,hD,hbound⟩ := original_coefficient_norm_exists G H A b
  obtain ⟨L,B,_hL,_hB,_ha,ht⟩ := actual_bump_tests b
  refine ⟨C₀,D₀,hC,hD,?_⟩
  intro i Q n p hi hQ hn hdegree
  have he := actualLimitCoefficients_eq_of_original G H A
    (originalCoefficients G H A) (originalExpansionConstant G H A) n
    (originalExpansionConstant_spec G H A).2 (i - 1) (by omega)
    (polynomialTestInSpace b L B ht (Polynomial.X * p))
  rw [polynomialTestInSpace_coe] at he
  change |actualLimitCoefficients G H (i - 1) n
    (huangPolynomialTest b (Polynomial.X * p))| ≤ _
  rw [he]
  exact hbound i Q n p hi hQ hn hdegree

end WP.V5.Spectral.SourceAssociations
