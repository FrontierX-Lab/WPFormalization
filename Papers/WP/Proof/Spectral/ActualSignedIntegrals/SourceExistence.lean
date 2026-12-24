import Papers.WP.Proof.Probability.SignedRadonPairingExt
import Papers.WP.Proof.Spectral.ActualSignedIntegrals.OrientedHeat

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology NNReal BigOperators
namespace WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.CriticalScattering
open WP.V5.Stage1.RegularizedHeat.SpectralCutoff
open WP.V5.Stage1.RegularizedHeat.ActualSignedRadon
open WP.Geometry.ActualOrientedPrimitive
open WP.Task2.CoefficientsWindows
/-- The unnormalized original real C_c(NNReal) four-term spectral
functional determines exactly ONE actual signed Radon quotient. Its type
contains only a bound measure variable; no proof-bearing actual pair is
expanded into the statement. Zero and embedded L2 modes and the quarter atom
are retained. No conventional Riesz representation is claimed. -/
theorem exists_unique_actual_compact_functional
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤) :
    ∃!m:WP.Probability.LocallyFiniteSignedRadonMeasure ℝ≥0,
      ∀F:CompactlySupportedContinuousMap ℝ≥0 ℝ,
      WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 m F=
      (∫x:ℝ,F (Real.toNNReal x) ∂PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG))-
      (1/(4*Real.pi))*(∫r:ℝ,(deriv (scatteringDeterminant Γ C E) ((1/2:ℂ)+(r:ℂ)*Complex.I)/
        scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)).re * F (Real.toNNReal (spectralEnergy r)))+
      (C.count:ℝ)/(2*Real.pi)*(∫r:ℝ,((deriv Complex.Gamma (1+(r:ℂ)*Complex.I)/
        Complex.Gamma (1+(r:ℂ)*Complex.I)).re+Real.log 2)*F (Real.toNNReal (spectralEnergy r)))-
      ((C.count:ℝ)-(scatteringMatrix Γ C E (1/2)).trace.re)/4*F (1/4:ℝ≥0) := by
  refine ⟨actualNNRealSigned Γ C E hG hE hf,?_,?_⟩
  · intro F
    exact actualNNReal_compact_source_formula Γ C E hG hE hf F
  · intro m hm
    apply WP.Probability.LocallyFiniteSignedRadonMeasure.pairing_ext
    intro F
    exact (hm F).trans (actualNNReal_compact_source_formula Γ C E hG hE hf F).symm

/-- ONE actual signed functional and ONE positive Radon difference pair,
chosen before ALL compact tests and complex times. The literal original
four-term compact formula, two separate compact frequency integrability
clauses, both heat integrabilities, the actual regularized spectral heat,
and the full TRUE ORIENTED primitive/repetition heat sum hold together.
Only the proof chooses the existing actual objects. -/
theorem exists_actual_compact_oriented_heat_pair
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤) :
    ∃(m:WP.Probability.LocallyFiniteSignedRadonMeasure ℝ≥0)
      (p:WP.Probability.RadonDifferencePair ℝ≥0),
      WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 p=m ∧
      (∀F:CompactlySupportedContinuousMap ℝ≥0 ℝ,
        WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 m F=
      (∫x:ℝ,F (Real.toNNReal x) ∂PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG))-
      (1/(4*Real.pi))*(∫r:ℝ,(deriv (scatteringDeterminant Γ C E) ((1/2:ℂ)+(r:ℂ)*Complex.I)/
        scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)).re * F (Real.toNNReal (spectralEnergy r)))+
      (C.count:ℝ)/(2*Real.pi)*(∫r:ℝ,((deriv Complex.Gamma (1+(r:ℂ)*Complex.I)/
        Complex.Gamma (1+(r:ℂ)*Complex.I)).re+Real.log 2)*F (Real.toNNReal (spectralEnergy r)))-
      ((C.count:ℝ)-(scatteringMatrix Γ C E (1/2)).trace.re)/4*F (1/4:ℝ≥0)) ∧
      (∀F:CompactlySupportedContinuousMap ℝ≥0 ℝ,
        Integrable (fun r:ℝ=>(deriv (scatteringDeterminant Γ C E) ((1/2:ℂ)+(r:ℂ)*Complex.I)/
          scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)).re *
            F (Real.toNNReal (spectralEnergy r))) ∧
        Integrable (fun r:ℝ=>((deriv Complex.Gamma (1+(r:ℂ)*Complex.I)/
          Complex.Gamma (1+(r:ℂ)*Complex.I)).re+Real.log 2)*
            F (Real.toNNReal (spectralEnergy r)))) ∧
      (∀z:ℂ,0<z.re→
        Integrable (fun x:ℝ≥0=>heatTest z (x:ℝ)) p.1.toMeasure ∧
        Integrable (fun x:ℝ≥0=>heatTest z (x:ℝ)) p.2.toMeasure ∧
        Summable (fun q:WP.Geometry.ActualOrientedPrimitive.Primitive Γ×ℕ=>
          ‖orientedRepetition Γ (geodesicHeatKernel z) q.1 q.2‖) ∧
        ((∫x:ℝ≥0,heatTest z (x:ℝ) ∂p.1.toMeasure)-
          (∫x:ℝ≥0,heatTest z (x:ℝ) ∂p.2.toMeasure)=
            regularizedSpectralHeat Γ C E hG z) ∧
        ((∫x:ℝ≥0,heatTest z (x:ℝ) ∂p.1.toMeasure)-
          (∫x:ℝ≥0,heatTest z (x:ℝ) ∂p.2.toMeasure)=
            ((OrbitSurface.area Γ univ).toReal:ℂ)*hyperbolicPlaneHeatDensity z+
              ∑'q:WP.Geometry.ActualOrientedPrimitive.Primitive Γ×ℕ,
                orientedRepetition Γ (geodesicHeatKernel z) q.1 q.2)) := by
  refine ⟨actualNNRealSigned Γ C E hG hE hf,actualNNRealPair Γ C E hG hE hf,rfl,?_,?_,?_⟩
  · intro F
    exact actualNNReal_compact_source_formula Γ C E hG hE hf F
  · intro F
    exact actualNNReal_compact_source_integrable Γ C E hE hf F
  · intro z hz
    have h:=actualNNReal_heat_oriented_identity Γ C E hG hE hf z hz
    exact ⟨h.1,h.2.1,h.2.2.1,actualNNReal_heat_functional Γ C E hG hE hf z hz,h.2.2.2⟩

end WP.V5.Stage1.RegularizedHeat.SignedIntegrals
