import Papers.WP.Proof.Spectral.ActualSignedIntegrals.NNRealCompact
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Heat

/-! The fixed actual NNReal Radon pair of (19.9), with its two individually
integrable complex heat tests, satisfies (19.14) in the genuine oriented
primitive convention. No arbitrary representative or Riesz input is added. -/
noncomputable section
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal BigOperators
namespace WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.Geometry.ActualOrientedPrimitive
open WP.Task2.CoefficientsWindows

/-- These are exactly the two positive Radon measures representing the
canonical actualNNRealSigned used by the compact-test formula (19.9). -/
theorem actualNNReal_oriented_fixed_representative
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0
      (actualNNRealPair Γ C E hG hE hf) = actualNNRealSigned Γ C E hG hE hf := rfl

/-- Both actual heat integrals and the full oriented orbital series are
absolutely convergent. Their difference is the actual geometric heat side. -/
theorem actualNNReal_heat_oriented_identity
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (z : ℂ) (hz : 0 < z.re) :
    Integrable (fun x : ℝ≥0 => heatTest z (x : ℝ))
      (actualNNRealPair Γ C E hG hE hf).1.toMeasure ∧
    Integrable (fun x : ℝ≥0 => heatTest z (x : ℝ))
      (actualNNRealPair Γ C E hG hE hf).2.toMeasure ∧
    Summable (fun p : WP.Geometry.ActualOrientedPrimitive.Primitive Γ × ℕ =>
      ‖orientedRepetition Γ (geodesicHeatKernel z) p.1 p.2‖) ∧
    (∫ x : ℝ≥0, heatTest z (x : ℝ) ∂(actualNNRealPair Γ C E hG hE hf).1.toMeasure) -
      (∫ x : ℝ≥0, heatTest z (x : ℝ) ∂(actualNNRealPair Γ C E hG hE hf).2.toMeasure) =
        ((OrbitSurface.area Γ univ).toReal : ℂ) * hyperbolicPlaneHeatDensity z +
          ∑' p : WP.Geometry.ActualOrientedPrimitive.Primitive Γ × ℕ,
            orientedRepetition Γ (geodesicHeatKernel z) p.1 p.2 := by
  have hi := actualNNReal_heat_integrable Γ C E hG hE hf z hz
  have ho := full_oriented_heat Γ hf z hz
  refine ⟨hi.1, hi.2, ho.1, ?_⟩
  rw [ho.2.1]
  exact actualNNReal_heat_geometric_identity Γ C E hG hE hf z hz

/-- Literal primitive-first, all-positive-repetition form of the SAME
particular NNReal Radon-pair heat functional. -/
theorem actualNNReal_heat_oriented_iterated
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (z : ℂ) (hz : 0 < z.re) :
    (∫ x : ℝ≥0, heatTest z (x : ℝ) ∂(actualNNRealPair Γ C E hG hE hf).1.toMeasure) -
      (∫ x : ℝ≥0, heatTest z (x : ℝ) ∂(actualNNRealPair Γ C E hG hE hf).2.toMeasure) =
        ((OrbitSurface.area Γ univ).toReal : ℂ) * hyperbolicPlaneHeatDensity z +
          ∑' u : WP.Geometry.ActualOrientedPrimitive.Primitive Γ, ∑' n : ℕ,
            orientedRepetition Γ (geodesicHeatKernel z) u n := by
  rw [← full_oriented_heat_eq_iterated Γ hf z hz]
  exact actualNNReal_heat_geometric_identity Γ C E hG hE hf z hz

end WP.V5.Stage1.RegularizedHeat.SignedIntegrals
