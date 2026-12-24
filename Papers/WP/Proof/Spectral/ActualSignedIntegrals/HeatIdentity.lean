import Papers.WP.Proof.Spectral.ActualSignedIntegrals.HeatL1

/-! OWN exact noncompact heat functional of the SAME actual local signed
pair. All integrals here are proved L1, not arbitrary zero-totalizations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology
namespace WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.ActualSignedRadon
open WP.V5.Stage1.RegularizedHeat.Classical

lemma heatTest_quarter (z : ℂ) : heatTest z (1/4)=Complex.exp (-z/4) := by
  unfold heatTest
  congr 1
  push_cast
  ring

/-- Exact source formula, all complex times Re z>0, zero/embedded point
modes and the original signed threshold atom retained. -/
theorem actual_heat_functional
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (z : ℂ) (hz : 0<z.re) :
    (∫x,heatTest z x ∂(actualSignedRadonPair Γ C E hG hE hf).1.toMeasure)-
      (∫x,heatTest z x ∂(actualSignedRadonPair Γ C E hG hE hf).2.toMeasure)=
      regularizedSpectralHeat Γ C E hG z := by
  let d:=actualContinuousDensity Γ C E
  let dp : ℝ→ℝ:=fun r : ℝ=>max (d r) 0
  let dn : ℝ→ℝ:=fun r : ℝ=>max (-d r) 0
  let hc:=actualContinuousDensity_continuous Γ C E hE hf
  let pp:=densityEnergyRadon dp (hc.max continuous_const)
  let pn:=densityEnergyRadon dn (hc.neg.max continuous_const)
  let c:=Real.toNNReal (-actualThreshold Γ C E)
  have hwhole:=actual_pair_heat_integrable Γ C E hG hE hf z hz
  have hpoint:Integrable (heatTest z)
      (PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)):=
    ((actual_selberg_heat Γ C E hG) hE hf z hz).1
  have hpp:Integrable (heatTest z) pp.toMeasure:=hwhole.1.right_of_add_measure
  have hpn:Integrable (heatTest z) pn.toMeasure:=hwhole.2.left_of_add_measure
  have hatom:Integrable (heatTest z) (c • Measure.dirac (1/4:ℝ)):=hwhole.2.right_of_add_measure
  have hip:Integrable (fun r : ℝ=>dp r • heatTest z (spectralEnergy r)):=
    (densityEnergy_integrable_iff _ _ (fun r : ℝ=>le_max_right _ _) _ (heatTest_continuous z)).mp hpp
  have hin:Integrable (fun r : ℝ=>dn r • heatTest z (spectralEnergy r)):=
    (densityEnergy_integrable_iff _ _ (fun r : ℝ=>le_max_right _ _) _ (heatTest_continuous z)).mp hpn
  have he : (fun r : ℝ=>dp r • heatTest z (spectralEnergy r)-dn r • heatTest z (spectralEnergy r))=
      (fun r : ℝ=>d r • heatTest z (spectralEnergy r)) := by
    funext r
    rw [←sub_smul]
    exact congrArg (fun a : ℝ=>a • heatTest z (spectralEnergy r))
      (max_zero_sub_max_neg_zero_eq_self _)
  have hdiff : (∫r : ℝ,dp r • heatTest z (spectralEnergy r))-
      (∫r : ℝ,dn r • heatTest z (spectralEnergy r))=
      ∫r : ℝ,d r • heatTest z (spectralEnergy r) := by
    rw [←integral_sub hip hin,he]
  have hs:=(actual_selberg_heat Γ C E hG) hE hf z hz
  let aq : ℂ:= -(1/(4*(Real.pi:ℂ)))
  let ag : ℂ:=(C.count:ℂ)/(2*(Real.pi:ℂ))
  have hd : (∫r : ℝ,d r • heatTest z (spectralEnergy r))=
      aq*(∫r : ℝ,Complex.exp (-z*((1/4:ℂ)+(r:ℂ)^2))*
        (deriv (scatteringDeterminant Γ C E) ((1/2:ℂ)+(r:ℂ)*Complex.I)/
          scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)))+
      ag*(∫r : ℝ,Complex.exp (-z*((1/4:ℂ)+(r:ℂ)^2))*
        (((deriv Complex.Gamma (1+(r:ℂ)*Complex.I)/
          Complex.Gamma (1+(r:ℂ)*Complex.I)).re+Real.log 2:ℝ):ℂ)) := by
    have hfunc : (fun r : ℝ=>d r • heatTest z (spectralEnergy r))=
        (fun r : ℝ=>aq*(Complex.exp (-z*((1/4:ℂ)+(r:ℂ)^2))*
          (deriv (scatteringDeterminant Γ C E) ((1/2:ℂ)+(r:ℂ)*Complex.I)/
            scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)))+
        ag*(Complex.exp (-z*((1/4:ℂ)+(r:ℂ)^2))*
          (((deriv Complex.Gamma (1+(r:ℂ)*Complex.I)/
            Complex.Gamma (1+(r:ℂ)*Complex.I)).re+Real.log 2:ℝ):ℂ))) := by
      funext r
      change (actualContinuousDensity Γ C E r:ℂ)*heatTest z (spectralEnergy r)=_
      rw [actualContinuousDensity_complex Γ C E hE hf r,heatTest_energy]
      dsimp only [aq,ag]
      ring
    rw [hfunc,integral_add ((hs.2.1).const_mul aq) ((hs.2.2.1).const_mul ag),
      integral_const_mul,integral_const_mul]
  rw [hd] at hdiff
  have hcoef : ((c:ℝ):ℂ)=((C.count:ℂ)-(scatteringMatrix Γ C E (1/2)).trace)/4 := by
    have hh:=congrArg Neg.neg (actualThreshold_complex Γ C E hE hf)
    simpa only [neg_neg] using hh.symm
  have hatomInt : (∫x,heatTest z x ∂(c • Measure.dirac (1/4:ℝ)))=
      (((C.count:ℂ)-(scatteringMatrix Γ C E (1/2)).trace)/4)*Complex.exp (-z/4) := by
    rw [integral_smul_nnreal_measure,integral_dirac]
    change ((c:ℝ):ℂ)*heatTest z (1/4)=_
    rw [hcoef,heatTest_quarter]
  change (∫x,heatTest z x ∂(PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)+pp.toMeasure))-
    (∫x,heatTest z x ∂(pn.toMeasure+c • Measure.dirac (1/4:ℝ)))=_
  rw [integral_add_measure hpoint hpp,integral_add_measure hpn hatom,
    densityEnergy_integral dp _ (fun r : ℝ=>le_max_right _ _) _ (heatTest_continuous z),
    densityEnergy_integral dn _ (fun r : ℝ=>le_max_right _ _) _ (heatTest_continuous z),hatomInt]
  unfold regularizedSpectralHeat
  dsimp only [aq,ag] at hdiff
  change (∫x,heatTest z x ∂PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG))+
      (∫r : ℝ,dp r • heatTest z (spectralEnergy r))-
      ((∫r : ℝ,dn r • heatTest z (spectralEnergy r))+
        (((C.count:ℂ)-(scatteringMatrix Γ C E (1/2)).trace)/4)*Complex.exp (-z/4))=_
  dsimp only [heatTest] at hdiff ⊢
  linear_combination hdiff

theorem actual_heat_geometric_identity
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (z : ℂ) (hz : 0<z.re) :
    (∫x,heatTest z x ∂(actualSignedRadonPair Γ C E hG hE hf).1.toMeasure)-
      (∫x,heatTest z x ∂(actualSignedRadonPair Γ C E hG hE hf).2.toMeasure)=
      ((OrbitSurface.area Γ univ).toReal:ℂ)*WP.Task2.CoefficientsWindows.hyperbolicPlaneHeatDensity z+
        WP.V5.Stage1.OrbitalGaussian.actualHeatOrbitalTail Γ (fun _=>0) z := by
  rw [actual_heat_functional Γ C E hG hE hf z hz]
  exact ((actual_selberg_heat Γ C E hG) hE hf z hz).2.2.2

end WP.V5.Stage1.RegularizedHeat.SignedIntegrals
