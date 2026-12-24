import Papers.WP.Proof.Spectral.RegularizedHeatSource.SignedRadonLowRestriction
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SignedDensityContinuity

/-! Restriction of the actual signed Radon measure to the open subquarter
energy range, on the identical carrier as the positive and cusp laws. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.PositiveDensityLimit
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.JointCompletion
open WP.V5.Spectral.PhysicalEnergy WP.V5.AmbientSpectral WP.V5.Spectral.AmbientPositive
open WP.V5.Spectral.PhysicalFamily WP.V5.Spectral.CriticalMeanProof
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open scoped _root_.Topology NNReal ENNReal CompactlySupported MatrixGroups UpperHalfPlane
open _root_.Topology WP.Probability

private def lowQuarterHomeomorph : ActualOperator.LowEnergy ≃ₜ Iio (1/4:ℝ≥0) where
  toFun e := ⟨⟨e.val,e.property.1⟩,by exact_mod_cast e.property.2⟩
  invFun x := ⟨x.val.val,x.val.property,by exact_mod_cast x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_real_toNNReal.comp continuous_subtype_val).congr
      (fun e : ActualOperator.LowEnergy => Real.toNNReal_of_nonneg e.property.1)
  continuous_invFun := (NNReal.continuous_coe.comp continuous_subtype_val).subtype_mk _

private def lowQuarterInclusion (e : ActualOperator.LowEnergy) : ℝ≥0 := (lowQuarterHomeomorph e).val

private theorem lowQuarterInclusion_eq (e : ActualOperator.LowEnergy) :
    lowQuarterInclusion e = Real.toNNReal e.val := by
  change (⟨e.val,e.property.1⟩ : ℝ≥0) = Real.toNNReal e.val
  exact (Real.toNNReal_of_nonneg e.property.1).symm

private theorem lowQuarterInclusion_open : IsOpenEmbedding lowQuarterInclusion :=
  isOpen_Iio.isOpenEmbedding_subtypeVal.comp lowQuarterHomeomorph.isOpenEmbedding

private theorem lowQuarterInclusion_range : range lowQuarterInclusion = Iio (1/4:ℝ≥0) := by
  ext x
  constructor
  · rintro ⟨e,rfl⟩
    exact (lowQuarterHomeomorph e).property
  · intro hx
    exact ⟨lowQuarterHomeomorph.symm ⟨x,hx⟩, congrArg Subtype.val (lowQuarterHomeomorph.apply_symm_apply _)⟩

private def lowQuarterExtensionFn (F : C_c(ActualOperator.LowEnergy,ℝ)) (x : ℝ≥0) : ℝ :=
  if hx : x ∈ Iio (1/4:ℝ≥0) then F (lowQuarterHomeomorph.symm ⟨x,hx⟩) else 0

private theorem lowQuarterExtensionFn_comp (F : C_c(ActualOperator.LowEnergy,ℝ)) (e : ActualOperator.LowEnergy) :
    lowQuarterExtensionFn F (lowQuarterInclusion e) = F e := by
  have he : lowQuarterInclusion e ∈ Iio (1/4:ℝ≥0) := (lowQuarterHomeomorph e).property
  rw [lowQuarterExtensionFn,dite_eq_left he]
  exact congrArg (fun e => F e) (lowQuarterHomeomorph.symm_apply_apply e)

private theorem lowQuarterExtensionFn_support (F : C_c(ActualOperator.LowEnergy,ℝ)) :
    Function.support (lowQuarterExtensionFn F) ⊆ lowQuarterInclusion '' tsupport F := by
  intro x hx
  by_cases hxU : x ∈ Iio (1/4:ℝ≥0)
  · let e := lowQuarterHomeomorph.symm ⟨x,hxU⟩
    have he : lowQuarterInclusion e=x := congrArg Subtype.val (lowQuarterHomeomorph.apply_symm_apply _)
    refine ⟨e,subset_closure ?_,he⟩
    rw [Function.mem_support] at hx ⊢
    simpa only [lowQuarterExtensionFn,dite_eq_left hxU] using hx
  · exact False.elim (hx (dite_eq_right hxU))

/-- Every compact test on the below-quarter open subspace extends by zero
to the full energy space. The transition at 1/4 lies off its compact support. -/
def lowQuarterExtension (F : C_c(ActualOperator.LowEnergy,ℝ)) : C_c(ℝ≥0,ℝ) := by
  let K := lowQuarterInclusion '' tsupport F
  have hK : IsCompact K := F.hasCompactSupport.image lowQuarterInclusion_open.continuous
  have hsub : Function.support (lowQuarterExtensionFn F) ⊆ K := lowQuarterExtensionFn_support F
  refine ⟨⟨lowQuarterExtensionFn F,?_⟩,hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)⟩
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ Iio (1/4:ℝ≥0)
  · have hUV : Continuous (fun x : Iio (1/4:ℝ≥0) => lowQuarterExtensionFn F x.val) := by
      have h := F.continuous.comp lowQuarterHomeomorph.symm.continuous
      convert h using 1
      ext y
      simp only [Function.comp_apply,lowQuarterExtensionFn,dite_eq_left y.property]
      rfl
    have hWithin : ContinuousWithinAt (lowQuarterExtensionFn F) (Iio (1/4:ℝ≥0)) x := by
      rw [continuousWithinAt_iff_continuousAt_domRestrict _ hx]
      change ContinuousAt (fun y : Iio (1/4:ℝ≥0) => lowQuarterExtensionFn F y.val) ⟨x,hx⟩
      exact hUV.continuousAt
    exact hWithin.continuousAt (isOpen_Iio.mem_nhds hx)
  · have hxK : x ∈ Kᶜ := by
      rintro ⟨e,_,rfl⟩
      exact hx (lowQuarterHomeomorph e).property
    refine (continuousAt_const : ContinuousAt (fun _ : ℝ≥0 => (0:ℝ)) x).congr ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    by_contra hn
    exact hy (hsub (fun h => hn h.symm))

theorem lowQuarterExtension_at_inclusion (F : C_c(ActualOperator.LowEnergy,ℝ)) (e : ActualOperator.LowEnergy) :
    lowQuarterExtension F (Real.toNNReal e.val) = F e := by
  rw [←lowQuarterInclusion_eq]
  exact lowQuarterExtensionFn_comp F e

theorem lowQuarterExtension_zero_above (F : C_c(ActualOperator.LowEnergy,ℝ)) (x : ℝ≥0)
    (hx : 1/4 ≤ (x:ℝ)) : lowQuarterExtension F x = 0 := by
  change lowQuarterExtensionFn F x=0
  apply dite_eq_right
  change ¬ x < (1/4:ℝ≥0)
  exact not_lt_of_ge (by exact_mod_cast hx)

private def restrictLowQuarterPositive (μ : LocallyFiniteRadonMeasure ℝ≥0) :
    LocallyFiniteRadonMeasure ActualOperator.LowEnergy := by
  let τ := Measure.comap lowQuarterInclusion μ.toMeasure
  letI : IsFiniteMeasureOnCompacts τ := ⟨fun K hK => by
    change Measure.comap lowQuarterInclusion μ.toMeasure K < ⊤
    rw [lowQuarterInclusion_open.measurableEmbedding.comap_apply]
    exact (hK.image lowQuarterInclusion_open.continuous).measure_lt_top⟩
  letI : LocallyCompactSpace ActualOperator.LowEnergy := lowQuarterInclusion_open.locallyCompactSpace
  letI : IsLocallyFiniteMeasure τ := isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
  exact ⟨τ,inferInstance,inferInstance⟩

private theorem restrictLowQuarterPositive_integral (μ : LocallyFiniteRadonMeasure ℝ≥0)
    (F : C_c(ActualOperator.LowEnergy,ℝ)) :
    (∫ x, F x ∂(restrictLowQuarterPositive μ).toMeasure) = ∫ x, lowQuarterExtension F x ∂μ.toMeasure := by
  change (∫ x, F x ∂Measure.comap lowQuarterInclusion μ.toMeasure) = _
  let h := lowQuarterInclusion_open.measurableEmbedding
  have hm := h.integral_map (μ:=Measure.comap lowQuarterInclusion μ.toMeasure) (lowQuarterExtension F)
  rw [h.map_comap,lowQuarterInclusion_range] at hm
  simp_rw [lowQuarterInclusion_eq,lowQuarterExtension_at_inclusion] at hm
  rw [←hm]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  exact dite_eq_right hx

private def restrictLowQuarterPair (p : RadonDifferencePair ℝ≥0) :
    RadonDifferencePair ActualOperator.LowEnergy := (restrictLowQuarterPositive p.1, restrictLowQuarterPositive p.2)

private theorem restrictLowQuarterPair_pairing (p : RadonDifferencePair ℝ≥0) (F : C_c(ActualOperator.LowEnergy,ℝ)) :
    radonDifferencePairing _ (restrictLowQuarterPair p) F = radonDifferencePairing _ p (lowQuarterExtension F) := by
  unfold radonDifferencePairing restrictLowQuarterPair
  rw [restrictLowQuarterPositive_integral, restrictLowQuarterPositive_integral]

/-- Literal measure restriction to the open subquarter interval, followed
by identification with the original low-energy carrier. -/
def restrictSignedLowQuarter : LocallyFiniteSignedRadonMeasure ℝ≥0 →
    LocallyFiniteSignedRadonMeasure ActualOperator.LowEnergy :=
  Quotient.lift (fun p => LocallyFiniteSignedRadonMeasure.ofDifference _ (restrictLowQuarterPair p)) (by
    intro p q hpq
    apply LocallyFiniteSignedRadonMeasure.pairing_ext
    intro F
    change radonDifferencePairing _ (restrictLowQuarterPair p) F =
      radonDifferencePairing _ (restrictLowQuarterPair q) F
    rw [restrictLowQuarterPair_pairing,restrictLowQuarterPair_pairing]
    exact hpq (lowQuarterExtension F))

theorem restrictSignedLowQuarter_pairing (p : LocallyFiniteSignedRadonMeasure ℝ≥0)
    (F : C_c(ActualOperator.LowEnergy,ℝ)) :
    LocallyFiniteSignedRadonMeasure.pairing _ (restrictSignedLowQuarter p) F =
      LocallyFiniteSignedRadonMeasure.pairing _ p (lowQuarterExtension F) := by
  refine Quotient.inductionOn p fun q => ?_
  exact restrictLowQuarterPair_pairing q F

def lowEnergyPositiveAsSigned (μ : LocallyFiniteRadonMeasure ActualOperator.LowEnergy) :
    LocallyFiniteSignedRadonMeasure ActualOperator.LowEnergy :=
  LocallyFiniteSignedRadonMeasure.ofDifference _ (μ,⟨0,inferInstance,inferInstance⟩)

theorem lowEnergyPositiveAsSigned_pairing (μ : LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
    (F : C_c(ActualOperator.LowEnergy,ℝ)) :
    LocallyFiniteSignedRadonMeasure.pairing _ (lowEnergyPositiveAsSigned μ) F = ∫ e, F e ∂μ.toMeasure := by
  change (∫ e, F e ∂μ.toMeasure)-(∫ e, F e ∂(0:Measure ActualOperator.LowEnergy)) = _
  rw [integral_zero_measure,sub_zero]

/-- An atom-free restriction at zero forces both actual Jordan sides to be
atom-free there. This uses a Borel singleton inside the open subquarter range. -/
theorem jordan_no_zero_of_lowQuarter_restriction
    (J : RadonDifferencePair ℝ≥0) (hJ : J.1.toMeasure ⟂ₘ J.2.toMeasure)
    (μ : LocallyFiniteRadonMeasure ActualOperator.LowEnergy) (hμ : μ.toMeasure {e | e.val=0} = 0)
    (hR : restrictSignedLowQuarter (LocallyFiniteSignedRadonMeasure.ofDifference _ J) =
      lowEnergyPositiveAsSigned μ) :
    J.1.toMeasure {0} = 0 ∧ J.2.toMeasure {0} = 0 := by
  let p := restrictLowQuarterPair J
  let : LocallyCompactSpace ActualOperator.LowEnergy := lowQuarterInclusion_open.locallyCompactSpace
  have hsum : p.1.toMeasure = μ.toMeasure + p.2.toMeasure := by
    let : IsLocallyFiniteMeasure (μ.toMeasure + p.2.toMeasure) := by
      constructor
      intro x
      obtain ⟨U,hU,hμ⟩ := μ.locallyFinite.finiteAtNhds x
      obtain ⟨V,hV,hp⟩ := p.2.locallyFinite.finiteAtNhds x
      refine ⟨U ∩ V,inter_mem hU hV,?_⟩
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨(measure_mono inter_subset_left).trans_lt hμ,
        (measure_mono inter_subset_right).trans_lt hp⟩
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro F
    have hInt (κ : LocallyFiniteRadonMeasure ActualOperator.LowEnergy) : Integrable (fun x => F x) κ.toMeasure :=
      F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
    have hp := congrArg (fun σ => LocallyFiniteSignedRadonMeasure.pairing _ σ F) hR
    rw [lowEnergyPositiveAsSigned_pairing] at hp
    change (∫ x, F x ∂p.1.toMeasure)-(∫ x, F x ∂p.2.toMeasure) = ∫ x, F x ∂μ.toMeasure at hp
    rw [integral_add_measure (hInt μ) (hInt p.2)]
    linarith
  let B : Set ActualOperator.LowEnergy := {e | e.val=0}
  have hB : lowQuarterInclusion '' B = {(0:ℝ≥0)} := by
    ext x
    constructor
    · rintro ⟨e,he,rfl⟩
      change e.val=0 at he
      rw [lowQuarterInclusion_eq,he,Real.toNNReal_zero]
      rfl
    · intro hx
      have h : x=0 := hx
      subst x
      refine ⟨⟨0,le_rfl,by norm_num⟩,rfl,?_⟩
      rw [lowQuarterInclusion_eq,Real.toNNReal_zero]
  have he : p.1.toMeasure B = p.2.toMeasure B := by
    rw [hsum,Measure.add_apply,hμ,zero_add]
  change Measure.comap lowQuarterInclusion J.1.toMeasure B =
    Measure.comap lowQuarterInclusion J.2.toMeasure B at he
  rw [lowQuarterInclusion_open.measurableEmbedding.comap_apply,
    lowQuarterInclusion_open.measurableEmbedding.comap_apply,hB] at he
  by_cases hZ : (0:ℝ≥0) ∈ hJ.nullSet
  · have hz : J.1.toMeasure {0}=0 := measure_mono_null (singleton_subset_iff.mpr hZ) hJ.measure_nullSet
    exact ⟨hz,he.symm.trans hz⟩
  · have hz : J.2.toMeasure {0}=0 := measure_mono_null (singleton_subset_iff.mpr hZ) hJ.measure_compl_nullSet
    exact ⟨he.trans hz,hz⟩

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

include hGraph E hE in
/-- The signed family, restricted as an actual measure below 1/4, is exactly
the original low-spectral law with its paper normalization. -/
theorem canonical_signed_below_quarter_restriction
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (D : ClassicalBorderedWPSource W M)
    (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S) (b : HuangBump) :
    ∃ (ν : PositiveDensity → LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
      (νInf : LocallyFiniteRadonMeasure ActualOperator.LowEnergy),
      AmbientCharacterization M ν ∧ AmbientCuspCharacterization.CuspCharacterization M νInf ∧
      νInf.toMeasure {e | e.val=0} = 0 ∧ (∀ lam, (ν lam).toMeasure {e | e.val=0} = 0) ∧
      ∀ (θ : ℝ≥0) (σ : LocallyFiniteSignedRadonMeasure ℝ≥0),
        (∀ F, LocallyFiniteSignedRadonMeasure.pairing _ σ F = wpCompactSignedLimit M θ F) →
        restrictSignedLowQuarter σ = lowEnergyPositiveAsSigned
          (if h : 0 < (θ:ℝ) then LocallyFiniteRadonMeasure.scale _ θ (ν ⟨(θ:ℝ)⁻¹,inv_pos.mpr h⟩) else νInf) := by
  obtain ⟨ν,νInf,hν,hInf,hZInf,hZ,hL⟩ := canonical_signed_below_quarter_pairings W hGraph E hE T MI AC M D S RH b
  refine ⟨ν,νInf,hν,hInf,hZInf,hZ,?_⟩
  intro θ σ hσ
  obtain ⟨gs,ns,hn,hRate⟩ := exists_cusp_genus_ratio_sequence θ θ.property
  apply LocallyFiniteSignedRadonMeasure.pairing_ext
  intro F
  rw [restrictSignedLowQuarter_pairing,hσ,lowEnergyPositiveAsSigned_pairing]
  have hK : HasCompactSupport (fun e : ActualOperator.LowEnergy => lowQuarterExtension F (Real.toNNReal e.val)) := by
    simp_rw [lowQuarterExtension_at_inclusion]
    exact F.hasCompactSupport
  rw [hL gs ns hn θ θ.property hRate (lowQuarterExtension F) (lowQuarterExtension_zero_above F) hK]
  simp_rw [lowQuarterExtension_at_inclusion]
  split_ifs with h
  · change (θ:ℝ)*(∫ e, F e ∂(ν ⟨(θ:ℝ)⁻¹,inv_pos.mpr h⟩).toMeasure) =
      ∫ e, F e ∂((θ:ℝ≥0∞) • (ν ⟨(θ:ℝ)⁻¹,inv_pos.mpr h⟩).toMeasure)
    rw [integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul]
  · rfl

end WP.V5.Stage1.RegularizedHeat
