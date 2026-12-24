import Papers.WP.Proof.Spectral.ActualSignedIntegrals.Push

/-! OWN explicit source C_c functional, on the SAME actual pair. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology
namespace WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.CriticalScattering
open WP.V5.Stage1.RegularizedHeat.SpectralCutoff
open WP.V5.Stage1.RegularizedHeat.ActualSignedRadon

theorem actual_compact_functional
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (F : CompactlySupportedContinuousMap ℝ ℝ) :
    Integrable (fun r=>actualContinuousDensity Γ C E r * F (spectralEnergy r)) ∧
    WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ
      (actualSignedRadon Γ C E hG hE hf) F=
      (∫x,F x ∂PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG))+
      (∫r,actualContinuousDensity Γ C E r * F (spectralEnergy r))+
      actualThreshold Γ C E * F (1/4) := by
  let dp : ℝ→ℝ:=fun r=>max (actualContinuousDensity Γ C E r) 0
  let dn : ℝ→ℝ:=fun r=>max (-actualContinuousDensity Γ C E r) 0
  let hc:=actualContinuousDensity_continuous Γ C E hE hf
  let pp:=densityEnergyRadon dp (hc.max continuous_const)
  let pn:=densityEnergyRadon dn (hc.neg.max continuous_const)
  let point:=actualPointRadon Γ C E hG hE hf
  let a:=actualThreshold Γ C E
  let c:=Real.toNNReal (-a)
  have hpp : Integrable F pp.toMeasure:=F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
  have hpn : Integrable F pn.toMeasure:=F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
  have hp : Integrable F point.toMeasure:=F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
  have hatom : Integrable F (c • Measure.dirac (1/4:ℝ)):=
    F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
  have hip : Integrable (fun r=>dp r * F (spectralEnergy r)) := by
    simpa only [smul_eq_mul] using (densityEnergy_integrable_iff dp
      (hc.max continuous_const) (fun r=>le_max_right _ _) F F.continuous).mp hpp
  have hin : Integrable (fun r=>dn r * F (spectralEnergy r)) := by
    simpa only [smul_eq_mul] using (densityEnergy_integrable_iff dn
      (hc.neg.max continuous_const) (fun r=>le_max_right _ _) F F.continuous).mp hpn
  have he : (fun r=>dp r * F (spectralEnergy r)-dn r * F (spectralEnergy r))=
      (fun r=>actualContinuousDensity Γ C E r * F (spectralEnergy r)) := by
    funext r
    rw [←sub_mul]
    exact congrArg (fun x=>x*F (spectralEnergy r)) (max_zero_sub_max_neg_zero_eq_self _)
  have hid : Integrable (fun r=>actualContinuousDensity Γ C E r * F (spectralEnergy r)) :=
    he ▸ hip.sub hin
  refine ⟨hid,?_⟩
  have hpInt : (∫x,F x ∂pp.toMeasure)=∫r,dp r * F (spectralEnergy r) := by
    simpa only [smul_eq_mul] using densityEnergy_integral dp
      (hc.max continuous_const) (fun r=>le_max_right _ _) F F.continuous
  have hnInt : (∫x,F x ∂pn.toMeasure)=∫r,dn r * F (spectralEnergy r) := by
    simpa only [smul_eq_mul] using densityEnergy_integral dn
      (hc.neg.max continuous_const) (fun r=>le_max_right _ _) F F.continuous
  have hdiff : (∫r,dp r * F (spectralEnergy r))-(∫r,dn r * F (spectralEnergy r))=
      ∫r,actualContinuousDensity Γ C E r * F (spectralEnergy r) := by
    rw [←integral_sub hip hin,he]
  have ha : 0≤-a := neg_nonneg.mpr (actual_threshold_atom_reality_and_bounds Γ C E hE hf).2.2
  have hca : (c:ℝ)=-a := Real.coe_toNNReal _ ha
  have hatomInt : (∫x,F x ∂(c • Measure.dirac (1/4:ℝ)))= -a * F (1/4) := by
    simp only [integral_smul_nnreal_measure,integral_dirac,NNReal.smul_def,smul_eq_mul,hca]
  rw [actualSignedRadon_pairing]
  change (∫x,F x ∂(point.toMeasure+pp.toMeasure))-
    (∫x,F x ∂(pn.toMeasure+c • Measure.dirac (1/4:ℝ)))=_
  rw [integral_add_measure hp hpp,integral_add_measure hpn hatom,hpInt,hnInt,hatomInt]
  change (∫x,F x ∂point.toMeasure)+(∫r,dp r * F (spectralEnergy r))-
    ((∫r,dn r * F (spectralEnergy r))+ -a*F (1/4))=
    (∫x,F x ∂point.toMeasure)+(∫r,actualContinuousDensity Γ C E r*F (spectralEnergy r))+a*F (1/4)
  linarith

end WP.V5.Stage1.RegularizedHeat.SignedIntegrals
