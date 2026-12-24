import Papers.WP.Proof.External.ActualResidualScattering
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ResidualCount
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.NegativeRepresentativeHeat

/-! The approved ordinary inputs are consumed on the actual fixed quotient.
The residual count is derived, not added as a hypothesis. The negative
measure here is the existing representative component, not a Jordan claim. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal
namespace WP.V5.Stage1.RegularizedHeat.ResidualVariation
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open SourceProposal ActualSignedRadon SignedIntegrals ResidualPoleBound
open ResidualPoleProposal ResidualFiniteCount NegativeRepresentative

theorem actual_counted_negative_density_heat
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ (M : ℕ) (s : Fin M → ℝ),
      actualPoleDictionary (scatteringDeterminant Γ C E) s ∧
      M ≤ CompleteFiniteType.negativeEuler Γ hf ∧
      ∀ t : ℝ, 0 < t →
        Integrable (fun r : ℝ => Real.exp (-t * spectralEnergy r) *
          max (-actualContinuousDensity Γ C E r) 0) ∧
        (∫ r : ℝ, Real.exp (-t * spectralEnergy r) *
          max (-actualContinuousDensity Γ C E r) 0) ≤
          (CompleteFiniteType.negativeEuler Γ hf : ℝ) / 2 +
            (C.count : ℝ) / (2 * Real.pi) * digammaHeatMass t := by
  obtain ⟨M, s, hdict, hs, hn⟩ := actual_residual_negative_heat Γ C E hG hE hf
    (Classical.actual_residual_pole_decomposition Γ C E)
  have hcount := actual_pole_dictionary_topological_count Γ C E hG hE hf M s hs hdict
  refine ⟨M, s, hdict, hcount, ?_⟩
  intro t ht
  refine ⟨(hn t ht).1, (hn t ht).2.trans ?_⟩
  have hc : (M : ℝ) ≤ (CompleteFiniteType.negativeEuler Γ hf : ℝ) := by
    exact_mod_cast hcount
  linarith

/-- No implementation constant occurs in the type of the final source
consumer; this intermediate direct computation is retained as INFO. -/
theorem actual_counted_negative_pair_heat
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (t : ℝ) (ht : 0 < t) :
    (∫ x : ℝ≥0, Real.exp (-t * (x : ℝ)) ∂(actualNNRealPair Γ C E hG hE hf).2.toMeasure) ≤
      (CompleteFiniteType.negativeEuler Γ hf : ℝ) / 2 +
        (C.count : ℝ) / (2 * Real.pi) * digammaHeatMass t + (C.count : ℝ) / 2 := by
  obtain ⟨_M, _s, _hdict, _hcount, hn⟩ := actual_counted_negative_density_heat Γ C E hG hE hf
  rw [actual_negative_pair_heat_identity Γ C E hG hE hf t ht]
  have ha := CriticalScattering.actual_threshold_atom_reality_and_bounds Γ C E hE hf
  have hc : -actualThreshold Γ C E ≤ (C.count : ℝ) / 2 := by
    have hl : -(C.count : ℝ) / 2 ≤ actualThreshold Γ C E := ha.2.1
    linarith
  have he : Real.exp (-t / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hnz : 0 ≤ -actualThreshold Γ C E := neg_nonneg.mpr ha.2.2
  exact add_le_add (hn t ht).2 ((mul_le_of_le_one_right hnz he).trans hc)

end WP.V5.Stage1.RegularizedHeat.ResidualVariation
