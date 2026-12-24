import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ActualEisensteinIdentification
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.RevisedPoleOrder
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.IntrinsicJordanHeat

/-! The pole count and the intrinsic heat inequalities use one Eisenstein family. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal BigOperators
namespace WP.V5.Stage1.RegularizedHeat.WeightedJordan
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open SourceProposal ActualSignedRadon SignedIntegrals ResidualVariation NegativeRepresentative
open ScatteringPhase WP.Geometry.ActualOrientedPrimitive WP.Task2.CoefficientsWindows

open Filter ResidualPoleProposal WP.V5.Stage1.ResidueRank PartialSpectral
open scoped ENNReal _root_.Topology

theorem joint_actual_scattering_and_intrinsic_heat :
    ∃ c : ℝ → ℝ, (∀ t, 0 < c t) ∧
      ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
        (C : Cusps.CuspAtlas Γ)
        (hf : OrbitSurface.area Γ univ ≠ ⊤),
        ∃ E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ, EisensteinIdentification Γ C E ∧
        (∃ (M : ℕ) (s : Fin M → ℝ),
      (∀ j, 1 / 2 < s j ∧ s j ≤ 1) ∧
      M ≤ 2 * CompleteFiniteType.geometricGenus Γ hf + CompleteFiniteType.cuspNumber Γ - 2 ∧
      ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 1 →
        MeromorphicAt (scatteringDeterminant Γ C E) (σ : ℂ) ∧
        (meromorphicOrderAt (scatteringDeterminant Γ C E) (σ : ℂ) < 0 ↔
          0 < poleMultiplicity s (σ : ℂ)) ∧
        (meromorphicOrderAt (scatteringDeterminant Γ C E) (σ : ℂ) < 0 →
          meromorphicOrderAt (scatteringDeterminant Γ C E) (σ : ℂ) =
            ((-(poleMultiplicity s (σ : ℂ) : ℤ)) : WithTop ℤ)) ∧
        ∃ (R : Matrix (Fin C.count) (Fin C.count) ℂ)
          (H : ℂ → Matrix (Fin C.count) (Fin C.count) ℂ)
          (G : ℂ → ℂ),
          (∀ a b, AnalyticAt ℂ (fun z => H z a b) (σ : ℂ)) ∧
          scatteringMatrix Γ C E =ᶠ[𝓝[≠] (σ : ℂ)]
            (fun z => H z + (z - (σ : ℂ))⁻¹ • R) ∧
          AnalyticAt ℂ G (σ : ℂ) ∧
          (fun z => (z - (σ : ℂ)) ^ R.rank * scatteringDeterminant Γ C E z) =ᶠ[𝓝[≠] (σ : ℂ)] G ∧
          poleMultiplicity s (σ : ℂ) ≤ R.rank ∧
          (σ < 1 → (R.rank : ℝ≥0∞) ≤ extendedDimension
            (Cusps.residualEigenspace C (ActualOperator.closedDifferentialGraph_singleValued Γ)
              (σ * (1 - σ)))) ∧
          (σ = 1 → (0 < C.count → R.rank = 1) ∧
            poleMultiplicity s (σ : ℂ) =
              if meromorphicOrderAt (scatteringDeterminant Γ C E) (σ : ℂ) < 0 then 1 else 0)) ∧
        let hG := ActualOperator.closedDifferentialGraph_singleValued Γ
        ∃ (m : WP.Probability.LocallyFiniteSignedRadonMeasure ℝ≥0)
        (j : WP.Probability.RadonDifferencePair ℝ≥0),
        WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 j = m ∧
        j.1.toMeasure ⟂ₘ j.2.toMeasure ∧
        (∀ q : WP.Probability.RadonDifferencePair ℝ≥0,
          WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 q = m →
          q.1.toMeasure ⟂ₘ q.2.toMeasure → q = j) ∧
        (∀ r : ℝ, scatteringDeterminant Γ C E ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) =
          scatteringDeterminant Γ C E (1 / 2) * Complex.exp (Complex.I * (phase Γ C E r : ℂ))) ∧
        (∀ r : ℝ, deriv (phase Γ C E) r = logarithmicDensity Γ C E r) ∧
        (∀ F : CompactlySupportedContinuousMap ℝ≥0 ℝ,
          WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 m F =
          (∫ x : ℝ, F (Real.toNNReal x)
            ∂PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)) -
          (1 / (4 * Real.pi)) * (∫ r : ℝ,
            (deriv (scatteringDeterminant Γ C E) ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) /
              scatteringDeterminant Γ C E ((1 / 2 : ℂ) + (r : ℂ) * Complex.I)).re *
                F (Real.toNNReal (spectralEnergy r))) +
          (C.count : ℝ) / (2 * Real.pi) * (∫ r : ℝ,
            ((deriv Complex.Gamma (1 + (r : ℂ) * Complex.I) /
              Complex.Gamma (1 + (r : ℂ) * Complex.I)).re + Real.log 2) *
              F (Real.toNNReal (spectralEnergy r))) -
          ((C.count : ℝ) - (scatteringMatrix Γ C E (1 / 2)).trace.re) / 4 *
            F (1 / 4 : ℝ≥0)) ∧
        (∀ z : ℂ, 0 < z.re →
          Integrable (fun x : ℝ≥0 => heatTest z (x : ℝ)) j.1.toMeasure ∧
          Integrable (fun x : ℝ≥0 => heatTest z (x : ℝ)) j.2.toMeasure ∧
          Summable (fun q : WP.Geometry.ActualOrientedPrimitive.Primitive Γ × ℕ =>
            ‖orientedRepetition Γ (geodesicHeatKernel z) q.1 q.2‖) ∧
          ((∫ x : ℝ≥0, heatTest z (x : ℝ) ∂j.1.toMeasure) -
            (∫ x : ℝ≥0, heatTest z (x : ℝ) ∂j.2.toMeasure) =
              regularizedSpectralHeat Γ C E hG z) ∧
          ((∫ x : ℝ≥0, heatTest z (x : ℝ) ∂j.1.toMeasure) -
            (∫ x : ℝ≥0, heatTest z (x : ℝ) ∂j.2.toMeasure) =
              ((OrbitSurface.area Γ univ).toReal : ℂ) * hyperbolicPlaneHeatDensity z +
                ∑' q : WP.Geometry.ActualOrientedPrimitive.Primitive Γ × ℕ,
                  orientedRepetition Γ (geodesicHeatKernel z) q.1 q.2)) ∧
        (∀ t : ℝ, 0 < t →
          Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) j.1.toMeasure ∧
          Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) j.2.toMeasure ∧
          Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ)))
            (j.1.toMeasure + j.2.toMeasure) ∧
          (∫ x, Real.exp (-t * (x : ℝ)) ∂j.2.toMeasure) ≤ c t *
            ((CompleteFiniteType.geometricGenus Γ hf : ℝ) +
              (CompleteFiniteType.cuspNumber Γ : ℝ)) ∧
          (0 < CompleteFiniteType.cuspNumber Γ →
            (∫ x, Real.exp (-t * (x : ℝ)) ∂(j.1.toMeasure + j.2.toMeasure)) /
                (CompleteFiniteType.cuspNumber Γ : ℝ) ≤
              (regularizedSpectralHeat Γ C E hG (t : ℂ)).re /
                (CompleteFiniteType.cuspNumber Γ : ℝ) +
              c t * (1 + (CompleteFiniteType.geometricGenus Γ hf : ℝ) /
                (CompleteFiniteType.cuspNumber Γ : ℝ)))) := by
  obtain ⟨c, hc, h⟩ := uniform_actual_intrinsic_jordan_heat_v12
  refine ⟨c, hc, ?_⟩
  intro Γ _ _ C hf
  obtain ⟨E, hE⟩ := EisensteinConstantTerm.exists_actual_eisenstein_identification Γ C hf
  exact ⟨E, hE, ResidualFiniteCount.revised_scattering_pole_order_and_count Γ C E hE hf,
    h Γ C E (ActualOperator.closedDifferentialGraph_singleValued Γ) hE hf⟩

end WP.V5.Stage1.RegularizedHeat.WeightedJordan
