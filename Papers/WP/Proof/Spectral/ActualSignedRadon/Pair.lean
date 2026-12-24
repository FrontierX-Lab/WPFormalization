import Papers.WP.Proof.Spectral.ActualSignedRadon.Energy
import Papers.WP.Proof.Probability.V5SignedRadonVague

/-! The SAME actual regularized spectral functional as a genuine local
signed Radon difference. No globally finite signed measure or uniform
short-orbit/phase/total-variation bound is asserted. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology
namespace WP.V5.Stage1.RegularizedHeat.ActualSignedRadon
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.CriticalScattering
open WP.V5.Stage1.RegularizedHeat.SpectralCutoff

/-- The real density is exactly the original complex source coefficient;
reality is proved from the SAME actual scattering determinant. -/
theorem actualContinuousDensity_complex
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤) (r : ℝ) :
    (actualContinuousDensity Γ C E r:ℂ)=
      -(1/(4*(Real.pi:ℂ)))*(deriv (scatteringDeterminant Γ C E) ((1/2:ℂ)+(r:ℂ)*Complex.I)/
        scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I))+
      (C.count:ℂ)/(2*(Real.pi:ℂ))*(((deriv Complex.Gamma (1+(r:ℂ)*Complex.I)/
        Complex.Gamma (1+(r:ℂ)*Complex.I)).re+Real.log 2:ℝ):ℂ) := by
  have h:=actual_scattering_ratio_real Γ C E hE hf r
  have he:((deriv (scatteringDeterminant Γ C E) ((1/2:ℂ)+(r:ℂ)*Complex.I)/
      scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)).re:ℂ)=
      deriv (scatteringDeterminant Γ C E) ((1/2:ℂ)+(r:ℂ)*Complex.I)/
        scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using h.symm
  unfold actualContinuousDensity
  rw [←he]
  push_cast
  simp only [Complex.ofReal_re]

/-- The exact REAL coefficient of the source energy1/4 atom. -/
def actualThreshold (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ) : ℝ :=
  (-(((C.count:ℂ)-(scatteringMatrix Γ C E (1/2)).trace)/4)).re

theorem actualThreshold_complex
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤) :
    -(((C.count:ℂ)-(scatteringMatrix Γ C E (1/2)).trace)/4)=
      -((Real.toNNReal (-actualThreshold Γ C E):ℝ):ℂ) := by
  have h:=actual_threshold_atom_reality_and_bounds Γ C E hE hf
  have ha:0≤-actualThreshold Γ C E :=neg_nonneg.mpr h.2.2
  have he:(Real.toNNReal (-actualThreshold Γ C E):ℝ)=-actualThreshold Γ C E:=Real.coe_toNNReal _ ha
  apply Complex.ext
  · change actualThreshold Γ C E= -((Real.toNNReal (-actualThreshold Γ C E):ℝ))
    rw [he,neg_neg]
  · simpa only [Complex.neg_im,Complex.ofReal_im,neg_zero] using h.1

/-- All terms are computed from the SAME actual operator/E/width-one cusp
atlas. Continuous positive/negative parts are pushed by1/4+r². The nonpositive
threshold atom is retained in the negative part, including count0. -/
def actualSignedRadonPair
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤) :
    WP.Probability.RadonDifferencePair ℝ := by
  let p:=actualPointRadon Γ C E hG hE hf
  let hc:=actualContinuousDensity_continuous Γ C E hE hf
  let positive:=densityEnergyRadon (fun r=>max (actualContinuousDensity Γ C E r) 0)
    (hc.max continuous_const)
  let negative:=densityEnergyRadon (fun r=>max (-actualContinuousDensity Γ C E r) 0)
    (hc.neg.max continuous_const)
  let atom : Measure ℝ:=(Real.toNNReal (-actualThreshold Γ C E)) • Measure.dirac (1/4)
  let : IsFiniteMeasureOnCompacts (p.toMeasure+positive.toMeasure):=
    ⟨fun K hK=>by
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top,hK.measure_lt_top⟩⟩
  let : IsFiniteMeasureOnCompacts (negative.toMeasure+atom):=
    ⟨fun K hK=>by
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top,hK.measure_lt_top⟩⟩
  exact (⟨p.toMeasure+positive.toMeasure,inferInstance,inferInstance⟩,
    ⟨negative.toMeasure+atom,inferInstance,inferInstance⟩)

def actualSignedRadon
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤) :
    WP.Probability.LocallyFiniteSignedRadonMeasure ℝ :=
  WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ
    (actualSignedRadonPair Γ C E hG hE hf)

/-- Both C_c integrals are genuinely finite. No infinity-minus-infinity
convention or global finiteness/variation hypothesis is used. -/
theorem actualSignedRadon_compact_integrable
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (F : CompactlySupportedContinuousMap ℝ ℝ) :
    Integrable F (actualSignedRadonPair Γ C E hG hE hf).1.toMeasure ∧
      Integrable F (actualSignedRadonPair Γ C E hG hE hf).2.toMeasure := by
  exact ⟨F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport,
    F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport⟩

theorem actualSignedRadon_pairing
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (F : CompactlySupportedContinuousMap ℝ ℝ) :
    WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ
      (actualSignedRadon Γ C E hG hE hf) F=
    (∫x,F x ∂(actualSignedRadonPair Γ C E hG hE hf).1.toMeasure)-
      (∫x,F x ∂(actualSignedRadonPair Γ C E hG hE hf).2.toMeasure) := rfl

end WP.V5.Stage1.RegularizedHeat.ActualSignedRadon
