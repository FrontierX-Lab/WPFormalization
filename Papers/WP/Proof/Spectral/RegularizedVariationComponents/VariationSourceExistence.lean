import Papers.WP.Proof.Spectral.RegularizedVariationComponents.WeightedDual
import Papers.WP.Proof.Spectral.ActualSignedIntegrals.SourceExistence

/-! Clean TYPE: one actual measure and one actual positive representative
pair precede all compact tests and all complex heat parameters. The paper's
V.12 dual consequence is proved here from the three approved ordinary
inputs; no Jordan decomposition is asserted by an implementation constant. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal BigOperators
namespace WP.V5.Stage1.RegularizedHeat.ResidualVariation
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open SourceProposal ActualSignedRadon SignedIntegrals ResidualPoleBound NegativeRepresentative
open WP.Geometry.ActualOrientedPrimitive WP.Task2.CoefficientsWindows

theorem uniform_actual_compact_heat_dual_bound :
    ∃ c : ℝ → ℝ, (∀ t, 0 < c t) ∧
      ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
        (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
        (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
        (_hE : EisensteinIdentification Γ C E) (_hf : OrbitSurface.area Γ univ ≠ ⊤),
      ∃ (m : WP.Probability.LocallyFiniteSignedRadonMeasure ℝ≥0)
        (p : WP.Probability.RadonDifferencePair ℝ≥0),
        WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 p = m ∧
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
          Integrable (fun x : ℝ≥0 => heatTest z (x : ℝ)) p.1.toMeasure ∧
          Integrable (fun x : ℝ≥0 => heatTest z (x : ℝ)) p.2.toMeasure ∧
          Summable (fun q : WP.Geometry.ActualOrientedPrimitive.Primitive Γ × ℕ =>
            ‖orientedRepetition Γ (geodesicHeatKernel z) q.1 q.2‖) ∧
          ((∫ x : ℝ≥0, heatTest z (x : ℝ) ∂p.1.toMeasure) -
            (∫ x : ℝ≥0, heatTest z (x : ℝ) ∂p.2.toMeasure) =
              ((OrbitSurface.area Γ univ).toReal : ℂ) * hyperbolicPlaneHeatDensity z +
                ∑' q : WP.Geometry.ActualOrientedPrimitive.Primitive Γ × ℕ,
                  orientedRepetition Γ (geodesicHeatKernel z) q.1 q.2)) ∧
        (∀ t : ℝ, 0 < t →
          Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.1.toMeasure ∧
          Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.2.toMeasure ∧
          (∫ x : ℝ≥0, Real.exp (-t * (x : ℝ)) ∂p.2.toMeasure) ≤
            c t * (OrbitSurface.area Γ univ).toReal / 2 ∧
          ∀ F : CompactlySupportedContinuousMap ℝ≥0 ℝ,
            (∀ x, |F x| ≤ Real.exp (-t * (x : ℝ))) →
            |WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 m F| ≤
              (regularizedSpectralHeat Γ C E hG (t : ℂ)).re +
                c t * (OrbitSurface.area Γ univ).toReal) := by
  refine ⟨heatVariationConstant, heatVariationConstant_pos, ?_⟩
  intro Γ _ _ C E hG hE hf
  refine ⟨actualNNRealSigned Γ C E hG hE hf, actualNNRealPair Γ C E hG hE hf,
    rfl, ?_, ?_, ?_⟩
  · intro F
    exact actualNNReal_compact_source_formula Γ C E hG hE hf F
  · intro z hz
    exact actualNNReal_heat_oriented_identity Γ C E hG hE hf z hz
  · intro t ht
    have hi := actualNNReal_heat_integrable Γ C E hG hE hf (t : ℂ)
      (by simpa only [Complex.ofReal_re] using ht)
    refine ⟨?_, ?_, actual_negative_pair_heat_area Γ C E hG hE hf t ht, ?_⟩
    · simpa only [real_heat_norm] using hi.1.norm
    · simpa only [real_heat_norm] using hi.2.norm
    · intro F hF
      exact actual_weighted_compact_dual_bound Γ C E hG hE hf t ht F hF

end WP.V5.Stage1.RegularizedHeat.ResidualVariation
