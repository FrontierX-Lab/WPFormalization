import Papers.WP.Proof.Spectral.ActualSignedIntegrals.Complete

/-! OWN source C_c([0,infinity)) functional, not a silent identification with C_c(R). A continuous retraction is used only inside integrals, whose actual support and absolute integrability were proved before this consumer. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology NNReal
namespace WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.CriticalScattering
open WP.V5.Stage1.RegularizedHeat.SpectralCutoff
open WP.V5.Stage1.RegularizedHeat.ActualSignedRadon

theorem actualNNReal_compact_functional
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) :
    Integrable (fun r=>actualContinuousDensity Γ C E r * F (Real.toNNReal (spectralEnergy r))) ∧
    WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0
      (actualNNRealSigned Γ C E hG hE hf) F=
      (∫x:ℝ,F (Real.toNNReal x) ∂PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG))+
      (∫r,actualContinuousDensity Γ C E r * F (Real.toNNReal (spectralEnergy r)))+
      actualThreshold Γ C E * F (1/4:ℝ≥0) := by
  let G : ℝ→ℝ:=fun x=>F (Real.toNNReal x)
  have hGc : Continuous G:=F.continuous.comp continuous_real_toNNReal
  have hnp : Integrable F (actualNNRealPair Γ C E hG hE hf).1.toMeasure:=
    F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
  have hnn : Integrable F (actualNNRealPair Γ C E hG hE hf).2.toMeasure:=
    F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
  have hm:=actualNNRealPair_embed Γ C E hG hE hf
  have hGp : Integrable G (actualSignedRadonPair Γ C E hG hE hf).1.toMeasure := by
    rw [←hm.1]
    apply (integrable_map_measure hGc.stronglyMeasurable.aestronglyMeasurable
      NNReal.continuous_coe.measurable.aemeasurable).mpr
    simpa only [G,Function.comp_def,Real.toNNReal_coe] using hnp
  have hGn : Integrable G (actualSignedRadonPair Γ C E hG hE hf).2.toMeasure := by
    rw [←hm.2]
    apply (integrable_map_measure hGc.stronglyMeasurable.aestronglyMeasurable
      NNReal.continuous_coe.measurable.aemeasurable).mpr
    simpa only [G,Function.comp_def,Real.toNNReal_coe] using hnn
  let dp : ℝ→ℝ:=fun r=>max (actualContinuousDensity Γ C E r) 0
  let dn : ℝ→ℝ:=fun r=>max (-actualContinuousDensity Γ C E r) 0
  let hc:=actualContinuousDensity_continuous Γ C E hE hf
  let pp:=densityEnergyRadon dp (hc.max continuous_const)
  let pn:=densityEnergyRadon dn (hc.neg.max continuous_const)
  let point:=actualPointRadon Γ C E hG hE hf
  let a:=actualThreshold Γ C E
  let c:=Real.toNNReal (-a)
  have hpp : Integrable G pp.toMeasure:=hGp.right_of_add_measure
  have hpn : Integrable G pn.toMeasure:=hGn.left_of_add_measure
  have hp : Integrable G point.toMeasure:=hGp.left_of_add_measure
  have hatom : Integrable G (c • Measure.dirac (1/4:ℝ)):=
    hGn.right_of_add_measure
  have hip : Integrable (fun r=>dp r * G (spectralEnergy r)) := by
    simpa only [smul_eq_mul] using (densityEnergy_integrable_iff dp
      (hc.max continuous_const) (fun r=>le_max_right _ _) G hGc).mp hpp
  have hin : Integrable (fun r=>dn r * G (spectralEnergy r)) := by
    simpa only [smul_eq_mul] using (densityEnergy_integrable_iff dn
      (hc.neg.max continuous_const) (fun r=>le_max_right _ _) G hGc).mp hpn
  have he : (fun r=>dp r * G (spectralEnergy r)-dn r * G (spectralEnergy r))=
      (fun r=>actualContinuousDensity Γ C E r * F (Real.toNNReal (spectralEnergy r))) := by
    funext r
    rw [←sub_mul]
    exact congrArg (fun x=>x*G (spectralEnergy r)) (max_zero_sub_max_neg_zero_eq_self _)
  have hid : Integrable (fun r=>actualContinuousDensity Γ C E r * F (Real.toNNReal (spectralEnergy r))) :=
    he ▸ hip.sub hin
  refine ⟨hid,?_⟩
  have hpInt : (∫x,G x ∂pp.toMeasure)=∫r,dp r * G (spectralEnergy r) := by
    simpa only [smul_eq_mul] using densityEnergy_integral dp
      (hc.max continuous_const) (fun r=>le_max_right _ _) G hGc
  have hnInt : (∫x,G x ∂pn.toMeasure)=∫r,dn r * G (spectralEnergy r) := by
    simpa only [smul_eq_mul] using densityEnergy_integral dn
      (hc.neg.max continuous_const) (fun r=>le_max_right _ _) G hGc
  have hdiff : (∫r,dp r * G (spectralEnergy r))-(∫r,dn r * G (spectralEnergy r))=
      ∫r,actualContinuousDensity Γ C E r * F (Real.toNNReal (spectralEnergy r)) := by
    rw [←integral_sub hip hin,he]
  have ha : 0≤-a := neg_nonneg.mpr (actual_threshold_atom_reality_and_bounds Γ C E hE hf).2.2
  have hca : (c:ℝ)=-a := Real.coe_toNNReal _ ha
  have hatomInt : (∫x,G x ∂(c • Measure.dirac (1/4:ℝ)))= -a * G (1/4) := by
    simp only [integral_smul_nnreal_measure,integral_dirac,NNReal.smul_def,smul_eq_mul,hca]
  have hembed:=actualNNReal_integrals_embed Γ C E hG hE hf G hGc
  have hnnG (x:ℝ≥0) : G (x:ℝ)=F x:=by simp only [G,Real.toNNReal_coe]
  simp_rw [hnnG] at hembed
  change (∫x:ℝ≥0,F x ∂(actualNNRealPair Γ C E hG hE hf).1.toMeasure)-
    (∫x:ℝ≥0,F x ∂(actualNNRealPair Γ C E hG hE hf).2.toMeasure)=_
  rw [hembed.1,hembed.2]
  have hquarter : G (1/4)=F (1/4:ℝ≥0) := by
    change F (Real.toNNReal (1/4:ℝ))=_
    congr 1
    rw [Real.toNNReal_div (by norm_num)]
    norm_num
  rw [←hquarter]
  change (∫x,G x ∂(point.toMeasure+pp.toMeasure))-
    (∫x,G x ∂(pn.toMeasure+c • Measure.dirac (1/4:ℝ)))=_
  rw [integral_add_measure hp hpp,integral_add_measure hpn hatom,hpInt,hnInt,hatomInt]
  change (∫x,G x ∂point.toMeasure)+(∫r,dp r * G (spectralEnergy r))-
    ((∫r,dn r * G (spectralEnergy r))+ -a*G (1/4))=
    (∫x,G x ∂point.toMeasure)+(∫r,actualContinuousDensity Γ C E r*G (spectralEnergy r))+a*G (1/4)
  linarith

/-- Every continuous nonnegative frequency density has absolutely integrable
pullback of an arbitrary NNReal compact test. The positive measure is the
actual quadratic-energy pushforward; no compact real extension is assumed. -/
lemma nnreal_energy_compact_integrable_nonneg (d:ℝ→ℝ) (hd:Continuous d) (hpos:∀r,0≤d r)
    (F:CompactlySupportedContinuousMap ℝ≥0 ℝ) :
    Integrable (fun r=>d r*F (Real.toNNReal (spectralEnergy r))) := by
  let p:=densityEnergyRadon d hd
  let q:=nonnegativeToNNReal p (densityEnergy_negative_zero d hd)
  have hF:Integrable F q.toMeasure:=F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
  have hp:Integrable (fun x:ℝ=>F (Real.toNNReal x)) p.toMeasure:=
    hF.comp_measurable continuous_real_toNNReal.measurable
  simpa only [smul_eq_mul] using
    (densityEnergy_integrable_iff d hd hpos (fun x=>F (Real.toNNReal x))
      (F.continuous.comp continuous_real_toNNReal)).mp hp

lemma nnreal_energy_compact_integrable (d:ℝ→ℝ) (hd:Continuous d)
    (F:CompactlySupportedContinuousMap ℝ≥0 ℝ) :
    Integrable (fun r=>d r*F (Real.toNNReal (spectralEnergy r))) := by
  have hp:=nnreal_energy_compact_integrable_nonneg (fun r=>max (d r) 0)
    (hd.max continuous_const) (fun r=>le_max_right _ _) F
  have hn:=nnreal_energy_compact_integrable_nonneg (fun r=>max (-d r) 0)
    (hd.neg.max continuous_const) (fun r=>le_max_right _ _) F
  convert hp.sub hn using 1
  funext r
  change d r * F (Real.toNNReal (spectralEnergy r))=
    max (d r) 0*F (Real.toNNReal (spectralEnergy r))-max (-d r) 0*F (Real.toNNReal (spectralEnergy r))
  rw [←sub_mul,max_zero_sub_max_neg_zero_eq_self]

/-- The two ORIGINAL separate frequency integrals of (19.9) are individually
absolutely integrable, not just their combined real density. -/
theorem actualNNReal_compact_source_integrable
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (F:CompactlySupportedContinuousMap ℝ≥0 ℝ) :
    Integrable (fun r:ℝ=>(deriv (scatteringDeterminant Γ C E) ((1/2:ℂ)+(r:ℂ)*Complex.I)/
      scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)).re *
        F (Real.toNNReal (spectralEnergy r))) ∧
    Integrable (fun r:ℝ=>((deriv Complex.Gamma (1+(r:ℂ)*Complex.I)/
      Complex.Gamma (1+(r:ℂ)*Complex.I)).re+Real.log 2)*
        F (Real.toNNReal (spectralEnergy r))) := by
  constructor
  · apply nnreal_energy_compact_integrable _ ?_ F
    apply continuous_iff_continuousAt.mpr
    intro r
    have hphi:=actual_scattering_determinant_critical Γ C E hE hf r
    have hne:scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)≠0 := by
      intro he
      rw [he,norm_zero] at hphi
      norm_num at hphi
    exact Complex.continuous_re.continuousAt.comp'
      ((hphi.1.deriv.div hphi.1 hne).continuousAt.comp'
        (f:=fun x:ℝ=>(1/2:ℂ)+(x:ℂ)*Complex.I) (x:=r) (by fun_prop))
  · apply nnreal_energy_compact_integrable _ ?_ F
    apply continuous_iff_continuousAt.mpr
    intro r
    have hgr:0<(1+(r:ℂ)*Complex.I).re:=by simp
    have hg:=gamma_analyticAt_right (1+(r:ℂ)*Complex.I) hgr
    have hc:ContinuousAt (fun x:ℝ=>(deriv Complex.Gamma (1+(x:ℂ)*Complex.I)/
        Complex.Gamma (1+(x:ℂ)*Complex.I)).re) r:=
      Complex.continuous_re.continuousAt.comp'
        ((hg.deriv.div hg (Complex.Gamma_ne_zero_of_re_pos hgr)).continuousAt.comp'
          (f:=fun x:ℝ=>1+(x:ℂ)*Complex.I) (x:=r) (by fun_prop))
    exact hc.add_const _

/-- Complete real-test version of the ORIGINAL split (19.9), on NNReal.
The prime is the complex s derivative, the point measure includes all zero
and embedded L2 modes, and the threshold atom is retained. -/
theorem actualNNReal_compact_source_formula
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (F:CompactlySupportedContinuousMap ℝ≥0 ℝ) :
    WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0
      (actualNNRealSigned Γ C E hG hE hf) F=
      (∫x:ℝ,F (Real.toNNReal x) ∂PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG))-
      (1/(4*Real.pi))*(∫r:ℝ,(deriv (scatteringDeterminant Γ C E) ((1/2:ℂ)+(r:ℂ)*Complex.I)/
        scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)).re * F (Real.toNNReal (spectralEnergy r)))+
      (C.count:ℝ)/(2*Real.pi)*(∫r:ℝ,((deriv Complex.Gamma (1+(r:ℂ)*Complex.I)/
        Complex.Gamma (1+(r:ℂ)*Complex.I)).re+Real.log 2)*F (Real.toNNReal (spectralEnergy r)))-
      ((C.count:ℝ)-(scatteringMatrix Γ C E (1/2)).trace.re)/4*F (1/4:ℝ≥0) := by
  have h:=actualNNReal_compact_functional Γ C E hG hE hf F
  obtain ⟨hp,hq⟩:=actualNNReal_compact_source_integrable Γ C E hE hf F
  have hi : (∫r:ℝ,actualContinuousDensity Γ C E r * F (Real.toNNReal (spectralEnergy r)))=
      -(1/(4*Real.pi))*(∫r:ℝ,(deriv (scatteringDeterminant Γ C E) ((1/2:ℂ)+(r:ℂ)*Complex.I)/
        scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)).re * F (Real.toNNReal (spectralEnergy r)))+
      (C.count:ℝ)/(2*Real.pi)*(∫r:ℝ,((deriv Complex.Gamma (1+(r:ℂ)*Complex.I)/
        Complex.Gamma (1+(r:ℂ)*Complex.I)).re+Real.log 2)*F (Real.toNNReal (spectralEnergy r))) := by
    calc
      _ = ∫r:ℝ, -(1/(4*Real.pi))*((deriv (scatteringDeterminant Γ C E)
          ((1/2:ℂ)+(r:ℂ)*Complex.I)/scatteringDeterminant Γ C E
            ((1/2:ℂ)+(r:ℂ)*Complex.I)).re*F (Real.toNNReal (spectralEnergy r)))+
        (C.count:ℝ)/(2*Real.pi)*(((deriv Complex.Gamma (1+(r:ℂ)*Complex.I)/
          Complex.Gamma (1+(r:ℂ)*Complex.I)).re+Real.log 2)*F (Real.toNNReal (spectralEnergy r))) := by
          apply integral_congr_ae
          filter_upwards [] with r
          unfold actualContinuousDensity
          ring
      _ = _ := by
        rw [integral_add (hp.const_mul _) (hq.const_mul _),integral_const_mul,integral_const_mul]
  have ha:actualThreshold Γ C E= -(((C.count:ℝ)-(scatteringMatrix Γ C E (1/2)).trace.re)/4) := by
    simp [actualThreshold]
  rw [h.2,hi,ha]
  ring

end WP.V5.Stage1.RegularizedHeat.SignedIntegrals
