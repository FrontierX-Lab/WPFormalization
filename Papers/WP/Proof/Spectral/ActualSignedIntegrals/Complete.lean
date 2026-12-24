import Papers.WP.Proof.Spectral.ActualSignedIntegrals.Compact
import Papers.WP.Proof.Spectral.ActualSignedIntegrals.NNReal
import Papers.WP.Proof.Spectral.ActualSignedIntegrals.HeatIdentity

/-! Exact NNReal/real heat bridge for the SAME actual local signed pair. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology NNReal
namespace WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.ActualSignedRadon

/-- Spaces are related by the literal coercion pushforward; no identification
of R with NNReal or truncation of genuine spectral mass is assumed. -/
theorem actualNNReal_integrals_embed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (F : ℝ→V) (hF : Continuous F) :
    ((∫x:ℝ≥0,F (x:ℝ) ∂(actualNNRealPair Γ C E hG hE hf).1.toMeasure)=
      ∫x,F x ∂(actualSignedRadonPair Γ C E hG hE hf).1.toMeasure) ∧
    ((∫x:ℝ≥0,F (x:ℝ) ∂(actualNNRealPair Γ C E hG hE hf).2.toMeasure)=
      ∫x,F x ∂(actualSignedRadonPair Γ C E hG hE hf).2.toMeasure) := by
  have h:=actualNNRealPair_embed Γ C E hG hE hf
  constructor
  · rw [←h.1,integral_map NNReal.continuous_coe.measurable.aemeasurable
      hF.stronglyMeasurable.aestronglyMeasurable]
  · rw [←h.2,integral_map NNReal.continuous_coe.measurable.aemeasurable
      hF.stronglyMeasurable.aestronglyMeasurable]

theorem actualNNReal_heat_integrable
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (z : ℂ) (hz : 0<z.re) :
    Integrable (fun x:ℝ≥0=>heatTest z (x:ℝ)) (actualNNRealPair Γ C E hG hE hf).1.toMeasure ∧
      Integrable (fun x:ℝ≥0=>heatTest z (x:ℝ)) (actualNNRealPair Γ C E hG hE hf).2.toMeasure := by
  have hR:=actual_pair_heat_integrable Γ C E hG hE hf z hz
  have hmap:=actualNNRealPair_embed Γ C E hG hE hf
  constructor
  · rw [←hmap.1] at hR
    exact hR.1.comp_measurable NNReal.continuous_coe.measurable
  · rw [←hmap.2] at hR
    exact hR.2.comp_measurable NNReal.continuous_coe.measurable

/-- The original full complex-time spectral expression is represented on
NNReal, including zero, embedded eigenvalues and the threshold atom. -/
theorem actualNNReal_heat_functional
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (z : ℂ) (hz : 0<z.re) :
    (∫x:ℝ≥0,heatTest z (x:ℝ) ∂(actualNNRealPair Γ C E hG hE hf).1.toMeasure)-
      (∫x:ℝ≥0,heatTest z (x:ℝ) ∂(actualNNRealPair Γ C E hG hE hf).2.toMeasure)=
      regularizedSpectralHeat Γ C E hG z := by
  have h:=actualNNReal_integrals_embed Γ C E hG hE hf (heatTest z) (heatTest_continuous z)
  rw [h.1,h.2]
  exact actual_heat_functional Γ C E hG hE hf z hz

theorem actualNNReal_heat_geometric_identity
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (z : ℂ) (hz : 0<z.re) :
    (∫x:ℝ≥0,heatTest z (x:ℝ) ∂(actualNNRealPair Γ C E hG hE hf).1.toMeasure)-
      (∫x:ℝ≥0,heatTest z (x:ℝ) ∂(actualNNRealPair Γ C E hG hE hf).2.toMeasure)=
      ((OrbitSurface.area Γ univ).toReal:ℂ)*WP.Task2.CoefficientsWindows.hyperbolicPlaneHeatDensity z+
        WP.V5.Stage1.OrbitalGaussian.actualHeatOrbitalTail Γ (fun _=>0) z := by
  have h:=actualNNReal_integrals_embed Γ C E hG hE hf (heatTest z) (heatTest_continuous z)
  rw [h.1,h.2]
  exact actual_heat_geometric_identity Γ C E hG hE hf z hz

end WP.V5.Stage1.RegularizedHeat.SignedIntegrals
