import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalExceptional
import Papers.WP.Proof.Critical.PantsEnergy.Mapping
import Papers.WP.Proof.Critical.PantsEnergy.Intensity
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseOrderedLimit
import Papers.WP.Proof.Probability.PointMeasureMapping
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.LocalCount

/-! The ordered positive eigenvalues of the original critical WP spectrum. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

universe u v w z

namespace WP.V5.Task2.CriticalMoving.Wrappers

open Set Filter MeasureTheory ProbabilityTheory WP.Probability
open WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.AmbientSpectral
open WP.V5.Stage1.PantsEnergy WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.ModelGap
open WP.V5.Stage1.PantsUI WP.V5.Stage1.PantsTrimming
open WP.RandomGeometry
open scoped ENNReal NNReal _root_.Topology CompactlySupported

private def waistPointMeasure (ξ : PointMeasure ActualOperator.LowEnergy) : PointMeasure ℝ≥0 where
  toMeasure := ξ.toMeasure.map energyHomeomorph.symm
  locallyFinite := by
    constructor
    intro s
    obtain ⟨U,hU,hfin⟩ := ξ.locallyFinite.finiteAtNhds (energyHomeomorph s)
    refine ⟨energyHomeomorph ⁻¹' U,energyHomeomorph.continuous.continuousAt hU,?_⟩
    rw [energyHomeomorph.symm.measurableEmbedding.map_apply]
    simpa only [←preimage_comp,Homeomorph.self_comp_symm,preimage_id] using hfin
  regular := Measure.Regular.map energyHomeomorph.symm
  integerOnRelCompact := by
    intro B hB hc
    rw [energyHomeomorph.symm.measurableEmbedding.map_apply]
    apply ξ.integerOnRelCompact _ (hB.preimage energyHomeomorph.symm.continuous.measurable)
    rw [←energyHomeomorph.symm.preimage_closure]
    exact energyHomeomorph.symm.isCompact_preimage.mpr hc

private theorem continuous_waistPointMeasure : Continuous waistPointMeasure := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro f
  have h (ξ : PointMeasure ActualOperator.LowEnergy) :
      (∫ x,f x ∂(waistPointMeasure ξ).toMeasure) =
        ∫ x,(f.comp energyHomeomorph.symm.toCocompactMap) x ∂ξ.toMeasure :=
    integral_map energyHomeomorph.symm.continuous.measurable.aemeasurable
      f.continuous.aestronglyMeasurable
  simp only [Function.comp_def,h]
  exact pointMeasure_vague_test_continuous (f.comp energyHomeomorph.symm.toCocompactMap)

private theorem energySymm_preimage_Iic (s : ℝ≥0) :
    energyHomeomorph.symm ⁻¹' Iic s = Iic (energyHomeomorph s) := by
  ext t
  exact energyOrderIso.symm_apply_le

private theorem waistPointMeasure_prefix (ξ : PointMeasure ActualOperator.LowEnergy)
    (s : ℝ≥0) :
    (waistPointMeasure ξ).toMeasure (Iic s) = ξ.toMeasure (Iic (energyHomeomorph s)) := by
  change (ξ.toMeasure.map energyHomeomorph.symm) (Iic s) = _
  rw [energyHomeomorph.symm.measurableEmbedding.map_apply,energySymm_preimage_Iic]

private def extendedEnergy (q : ℝ≥0∞) : Icc (0:ℝ) (1/4) :=
  if q = ∞ then ⟨1/4,by norm_num⟩ else
    ⟨(energyHomeomorph q.toNNReal).val,
      (energyHomeomorph q.toNNReal).property.1,(energyHomeomorph q.toNNReal).property.2.le⟩

private theorem extendedEnergy_strictMono : StrictMono extendedEnergy := by
  intro q r h
  have hq : q ≠ ∞ := ne_of_lt (h.trans_le le_top)
  by_cases hr : r = ∞
  · rw [hr,extendedEnergy,ite_eq_right hq,extendedEnergy,ite_eq_left rfl]
    exact (energyHomeomorph q.toNNReal).property.2
  · rw [extendedEnergy,ite_eq_right hq,extendedEnergy,ite_eq_right hr]
    apply energyMap_strictMono
    rw [←ENNReal.coe_lt_coe,ENNReal.coe_toNNReal hq,ENNReal.coe_toNNReal hr]
    exact h

private theorem extendedEnergy_surjective : Function.Surjective extendedEnergy := by
  intro y
  by_cases h : y.val = 1/4
  · refine ⟨∞,Subtype.ext ?_⟩
    simp [extendedEnergy,h]
  · let e : ActualOperator.LowEnergy := ⟨y.val,y.property.1,lt_of_le_of_ne y.property.2 h⟩
    refine ⟨(energyHomeomorph.symm e : ℝ≥0∞),Subtype.ext ?_⟩
    simp only [extendedEnergy,ite_eq_right ENNReal.coe_ne_top,ENNReal.toNNReal_coe,
      Homeomorph.apply_symm_apply,e]

private theorem continuous_extendedEnergy : Continuous extendedEnergy :=
  (extendedEnergy_strictMono.orderIsoOfSurjective extendedEnergy extendedEnergy_surjective).toHomeomorph.continuous

private def chartedCriticalEnergy (ξ : PointMeasure ActualOperator.LowEnergy) (j : ℕ) : ℝ :=
  (extendedEnergy (orderedPoint (waistPointMeasure ξ) j)).val

private theorem chartedCriticalEnergy_le_iff (ξ : PointMeasure ActualOperator.LowEnergy)
    (j : ℕ) (t : ActualOperator.LowEnergy) :
    chartedCriticalEnergy ξ j ≤ t.val ↔ (j:ℝ≥0∞) < ξ.toMeasure (Iic t) := by
  let q := orderedPoint (waistPointMeasure ξ) j
  let s := energyHomeomorph.symm t
  have hCount := (waistPointMeasure ξ).count_spec ℝ≥0 (nnrealPrefixWindow s)
  change (waistPointMeasure ξ).toMeasure (Iic s) = _ at hCount
  rw [waistPointMeasure_prefix,Homeomorph.apply_symm_apply] at hCount
  rw [hCount,Nat.cast_lt,←orderedPoint_le_iff]
  change (extendedEnergy q).val ≤ t.val ↔ q ≤ (s:ℝ≥0∞)
  by_cases h : q = ∞
  · simpa [h,extendedEnergy] using t.property.2
  · rw [extendedEnergy,ite_eq_right h,←ENNReal.coe_toNNReal h,ENNReal.coe_le_coe]
    change energyOrderIso q.toNNReal ≤ t ↔ q.toNNReal ≤ energyOrderIso.symm t
    exact energyOrderIso.le_symm_apply.symm

/-- The positive energy of rank `j+1`, with multiplicity. A missing subquarter
rank has the original threshold value one quarter. -/
def orderedCriticalEnergy (ξ : PointMeasure ActualOperator.LowEnergy) (j : ℕ) : ℝ :=
  sInf (insert (1 / 4) (Subtype.val '' {t : ActualOperator.LowEnergy |
    (j : ℝ≥0∞) < ξ.toMeasure (Iic t)}))

private theorem orderedCriticalEnergy_eq_charted (ξ : PointMeasure ActualOperator.LowEnergy) (j : ℕ) :
    orderedCriticalEnergy ξ j = chartedCriticalEnergy ξ j := by
  let q := chartedCriticalEnergy ξ j
  have hq₀ : 0 ≤ q := (extendedEnergy (orderedPoint (waistPointMeasure ξ) j)).property.1
  have hq₁ : q ≤ 1 / 4 := (extendedEnergy (orderedPoint (waistPointMeasure ξ) j)).property.2
  let S := insert (1 / 4) (Subtype.val '' {t : ActualOperator.LowEnergy |
    (j : ℝ≥0∞) < ξ.toMeasure (Iic t)})
  have hLower : ∀ x ∈ S, q ≤ x := by
    rintro x (rfl | ⟨t, ht, rfl⟩)
    · exact hq₁
    · exact (chartedCriticalEnergy_le_iff ξ j t).mpr ht
  have hQuarter : (1 / 4 : ℝ) ∈ S := mem_insert _ _
  have hBounded : BddBelow S := ⟨q, hLower⟩
  change sInf S = q
  refine le_antisymm ?_ (le_csInf ⟨_, hQuarter⟩ hLower)
  by_cases h : q < 1 / 4
  · let t : ActualOperator.LowEnergy := ⟨q, hq₀, h⟩
    exact csInf_le hBounded (mem_insert_of_mem _ ⟨t, (chartedCriticalEnergy_le_iff ξ j t).mp le_rfl, rfl⟩)
  · exact (csInf_le hBounded hQuarter).trans (le_of_not_gt h)

/-- The literal energy stays in the closed interval, including the missing-rank threshold. -/
theorem orderedCriticalEnergy_mem_Icc (ξ : PointMeasure ActualOperator.LowEnergy) (j : ℕ) :
    orderedCriticalEnergy ξ j ∈ Icc (0 : ℝ) (1 / 4) := by
  rw [orderedCriticalEnergy_eq_charted]
  exact (extendedEnergy (orderedPoint (waistPointMeasure ξ) j)).property

theorem continuous_orderedCriticalEnergy (j : ℕ) : Continuous (fun ξ => orderedCriticalEnergy ξ j) := by
  simp only [orderedCriticalEnergy_eq_charted]
  exact continuous_subtype_val.comp (continuous_extendedEnergy.comp
    ((continuous_orderedPoint j).comp continuous_waistPointMeasure))

/-- A closed subquarter threshold reads the literal point multiplicities. -/
theorem orderedCriticalEnergy_le_iff (ξ : PointMeasure ActualOperator.LowEnergy)
    (j : ℕ) (t : ActualOperator.LowEnergy) :
    orderedCriticalEnergy ξ j ≤ t.val ↔ (j : ℝ≥0∞) < ξ.toMeasure (Iic t) := by
  rw [orderedCriticalEnergy_eq_charted, chartedCriticalEnergy_le_iff]

/-- The same original spectral enumeration, capped only when a positive
subquarter rank is absent. -/
def originalCriticalEnergy {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (S : SpectralGeometry H)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (j : ℕ) : ℝ :=
  min ((S.positiveEigenvalue X (j+1)).getD (1/4)) (1/4)

theorem originalCriticalEnergy_present {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (S : SpectralGeometry H)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (j : ℕ) :
    originalCriticalEnergy S X j < 1/4 ↔
      ∃ ell, S.positiveEigenvalue X (j+1) = some ell ∧ ell < 1/4 := by
  cases h : S.positiveEigenvalue X (j+1) <;> simp [originalCriticalEnergy,h,min_lt_iff]

/-- The topological rank readout is the given physical repeated eigenvalue,
using the same closed graph, enumeration and positive eigenspaces. -/
theorem source_orderedCriticalEnergy_eq_original {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
    (R : SpectralClassicalRegularity W hGraph) (S : SpectralGeometry H)
    (RH : HuangSpectralRealization G H A S) {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (j : ℕ) :
    orderedCriticalEnergy (sourceActualPoint W hGraph R g n X) j = originalCriticalEnergy S X j := by
  let ξ := sourceActualPoint W hGraph R g n X
  have hPrefix (t : ActualOperator.LowEnergy) :
      ξ.toMeasure (Iic t) = (huangPositiveCount S X t.val:ℝ≥0∞) := by
    dsimp only [ξ]
    rw [sourceActualPoint_of_stable W hGraph R g n hs]
    exact WP.V5.Spectral.PositiveBudgets.actual_prefix_eq_count
      A.ambient B W S (AmbientSpectralRealization.ofLegacy RH) hGraph g n hs X t.val t.property.2
  have hMatch (t : ActualOperator.LowEnergy) :
      orderedCriticalEnergy ξ j ≤ t.val ↔ originalCriticalEnergy S X j ≤ t.val := by
    rw [orderedCriticalEnergy_le_iff,hPrefix,Nat.cast_lt,WP.V5.Spectral.PositiveBudgets.source_positive_count_has_rank_iff S X j t.val
      (RH.finite_below g n X t.val t.property.2)]
    have hQuarter : ¬ (4:ℝ)⁻¹ ≤ t.val := by
      simpa only [one_div] using (not_le_of_gt t.property.2)
    cases h : S.positiveEigenvalue X (j+1) with
    | none => simp [originalCriticalEnergy,h,hQuarter]
    | some ell => simp [originalCriticalEnergy,h,min_le_iff,hQuarter]
  have hOriginal : 0 ≤ originalCriticalEnergy S X j ∧ originalCriticalEnergy S X j ≤ 1/4 := by
    refine ⟨?_,min_le_right _ _⟩
    unfold originalCriticalEnergy
    apply le_min _ (by norm_num)
    cases h : S.positiveEigenvalue X (j+1) with
    | none => norm_num
    | some ell => exact (S.positive X _ ell h).le
  let u := extendedEnergy (orderedPoint (waistPointMeasure ξ) j)
  simp only [orderedCriticalEnergy_eq_charted] at hMatch
  rw [orderedCriticalEnergy_eq_charted]
  change u.val = originalCriticalEnergy S X j
  apply le_antisymm
  · by_contra! h
    let t : ActualOperator.LowEnergy := ⟨originalCriticalEnergy S X j,hOriginal.1,h.trans_le u.property.2⟩
    exact h.not_ge ((hMatch t).mpr le_rfl)
  · by_contra! h
    let t : ActualOperator.LowEnergy := ⟨u.val,u.property.1,h.trans_le hOriginal.2⟩
    exact h.not_ge ((hMatch t).mp le_rfl)

/-- Every fixed rank of the critical Poisson process lies strictly below one quarter almost surely. -/
theorem orderedCriticalEnergy_ae_present
    (c : ℝ) (hc : 0 < c) (hE : ModelEnergyRange)
    [IsFiniteMeasureOnCompacts (energyIntensity c hE)]
    (Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy))
    (hQ : IsPoissonPointProcessLawAllFinite ActualOperator.LowEnergy (energyIntensity c hE) Q) (j : ℕ) :
    ∀ᵐ ξ ∂(Q : Measure _), orderedCriticalEnergy ξ j < 1/4 := by
  let f := energyHomeomorph.symm
  let ν := (energyIntensity c hE).map f
  have hMap : ν = criticalPantsLengthIntensity c := by
    dsimp only [ν]
    rw [←pushedWaistIntensity_eq_original c hE]
    change ((criticalPantsLengthIntensity c).map energyHomeomorph).map f = _
    rw [Measure.map_map f.continuous.measurable energyHomeomorph.continuous.measurable,
      Homeomorph.symm_comp_self,Measure.map_id]
  let : IsFiniteMeasureOnCompacts ν := hMap.symm ▸ inferInstance
  let : LocallyCompactSpace ActualOperator.LowEnergy := energyHomeomorph.locallyCompactSpace_iff.mp inferInstance
  obtain ⟨T,P,_hT,hLaw,hTmeasure,hPois⟩ := poisson_mapping_allFinite (energyIntensity c hE) Q hQ f
    f.continuous.measurable
  have hMass (s : ℝ≥0) : (ν (Iic s)).toReal = mass c s := by
    have hNonneg : 0 ≤ mass c s := by
      rw [physical_mass_closed c s s.property]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_cosh _))
    dsimp only [ν]
    rw [f.measurableEmbedding.map_apply,energySymm_preimage_Iic]
    change (energyIntensity c hE {x : ActualOperator.LowEnergy | x.val ≤ modelEnergy s}).toReal = _
    rw [original_energy_prefix_at_waist c hE s s.property,ENNReal.toReal_ofReal hNonneg]
  have hPrefix (x : ℝ) (hx : 0 ≤ x) :
      ∃ s : ℝ≥0, (ν (Iic s)).toReal = x := by
    obtain ⟨b,hb,hx'⟩ := ((eventually_ge_atTop (0:ℝ)).and
      ((physical_mass_tendsto_infinity c hc).eventually_ge_atTop x)).exists
    have hCont : ContinuousOn (mass c) (Icc (0:ℝ) b) :=
      (continuous_const.mul (((Real.continuous_cosh.comp (continuous_id.div_const 2)).sub
        continuous_const))).continuousOn.congr (fun s hs => physical_mass_closed c s hs.1)
    have hzero : mass c 0 = 0 := by rw [physical_mass_closed c 0 le_rfl]; simp
    have hx'' : x ∈ Icc (mass c 0) (mass c b) := ⟨by simpa only [hzero] using hx,hx'⟩
    obtain ⟨s,hs,hsx⟩ := intermediate_value_Icc hb hCont hx''
    exact ⟨⟨s,hs.1⟩,(hMass _).trans hsx⟩
  have hp := (poissonPointProcessLaw_allFinite_iff_relCompact ℝ≥0 ν P).mp hPois
  have hRanks := poisson_ae_orderedPoint_finite_of_prefix_mass ν hPrefix P hp
  have hEvent : MeasurableSet {ζ : PointMeasure ℝ≥0 | orderedPoint ζ j < ∞} :=
    measurableSet_lt (continuous_orderedPoint j).measurable measurable_const
  have hPull := (hLaw.ae_iff (measurableSet_setOfPred.mp hEvent)).mpr (hRanks.mono fun ζ hζ => hζ j)
  filter_upwards [hPull,hTmeasure] with ξ hrank hmeasure
  have hEq : T ξ = waistPointMeasure ξ := pointMeasure_ext_toMeasure hmeasure
  have hfin : orderedPoint (waistPointMeasure ξ) j < ∞ := hEq ▸ hrank
  rw [orderedCriticalEnergy_eq_charted]
  change (extendedEnergy (orderedPoint (waistPointMeasure ξ) j)).val < 1/4
  rw [extendedEnergy,ite_eq_right hfin.ne]
  exact (energyHomeomorph _).property.2

private theorem lawConverges_rank_presence {Ω : ℕ → Type u} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    (Y : ∀ i, Ω i → ℝ) (Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy))
    (Z : PointMeasure ActualOperator.LowEnergy → ℝ)
    (hμ : ∀ᶠ i in atTop, IsProbabilityMeasure (μ i))
    (hY : ∀ᶠ i in atTop, Measurable (Y i)) (hZ : Measurable Z)
    (hPresent : ∀ᵐ ξ ∂(Q : Measure _), Z ξ < 1/4)
    (hLaw : LawConverges μ Y Q Z) :
    Tendsto (fun i => μ i {X | Y i X < 1/4}) atTop (𝓝 1) := by
  let F (t : ℝ) : ℕ := if t < 1/4 then 1 else 0
  have hF : Measurable F :=
    measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const
  have hCont : ∀ᵐ ξ ∂(Q : Measure _), ContinuousAt F (Z ξ) := by
    filter_upwards [hPresent] with ξ hξ
    apply (continuousAt_const (y := (1:ℕ))).congr
    filter_upwards [Iio_mem_nhds hξ] with t ht
    exact (ite_eq_left ht).symm
  let f := BoundedContinuousFunction.mkOfDiscrete
    (fun n : ℕ => if n = 1 then (1:ℝ) else 0) 1
    (by intro x y; split_ifs <;> norm_num)
  have hTest (t : ℝ) : f (F t) = if t < 1/4 then (1:ℝ) else 0 := by
    change (if F t = 1 then (1:ℝ) else 0) = _
    simp [F]
  have h := lawConverges_comp_of_eventually_ae_continuous μ Y Q Z F hμ
    (hY.mono fun _ hi => hi.aemeasurable) hZ.aemeasurable hF hCont hLaw f
  have hlim : (∫ ξ, f (F (Z ξ)) ∂(Q : Measure _)) = 1 := by
    have hEq : (fun ξ => f (F (Z ξ))) =ᵐ[(Q : Measure _)] fun _ => (1:ℝ) := by
      filter_upwards [hPresent] with ξ hξ
      rw [hTest,ite_eq_left hξ]
    rw [integral_congr_ae hEq,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  rw [hlim] at h
  have ht := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_one] at ht
  apply ht.congr'
  filter_upwards [hY] with i hi
  have hEq : (fun X => f (F (Y i X))) = ({X | Y i X < 1/4} : Set (Ω i)).indicator (1 : Ω i → ℝ) := by
    funext X
    simp only [hTest,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply]
  rw [hEq,integral_indicator_one (measurableSet_lt hi measurable_const),measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The first fixed positive spectral ranks converge jointly to the order
statistics of the physical critical Poisson measure. Every fixed rank is
present below one quarter with WP probability tending to one. -/
theorem original_critical_ordered_spectrum
    {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (R : SpectralClassicalRegularity W (closed_source_graph_certificates W))
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S) (b : HuangBump)
    (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (gs ns : ℕ → ℕ)
    (c : ℝ) (hc : 0 < c) (hgs : Tendsto gs atTop atTop)
    (hn : Tendsto (fun i => (ns i:ℝ)/Real.sqrt (gs i:ℝ)) atTop (𝓝 c)) :
    let μ (i : ℕ) := wpProbability G (gs i) (ns i)
    ∃ (hE : ModelEnergyRange) (hν : IsFiniteMeasureOnCompacts (energyIntensity c hE)),
      ∃ Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
        (let _ := hν; IsPoissonPointProcessLaw ActualOperator.LowEnergy
          (energyIntensity c hE) Q) ∧
        (∀ k : ℕ, LawConverges μ (fun _ X (j : Fin k) => originalCriticalEnergy S X j.val)
          Q (fun ξ (j : Fin k) => orderedCriticalEnergy ξ j.val)) ∧
        ∀ j : ℕ, Tendsto (fun i => μ i {X |
          ∃ ell, S.positiveEigenvalue X (j+1) = some ell ∧ ell < 1/4}) atTop (𝓝 1) := by
  let hGraph := closed_source_graph_certificates W
  let μ (i : ℕ) := wpProbability G (gs i) (ns i)
  let Ξ (i : ℕ) := sourceActualPoint W hGraph R (gs i) (ns i)
  let (i : ℕ) : IsFiniteMeasure (μ i) := wpProbability_isFinite G (gs i) (ns i)
  have hStable : ∀ᶠ i in atTop, WP.Stable (gs i) (ns i) :=
    (hgs.eventually (eventually_ge_atTop (2:ℕ))).mono fun i hi => by unfold WP.Stable; omega
  have hProb : ∀ᶠ i in atTop, IsProbabilityMeasure (μ i) :=
    hStable.mono fun i hs => wpProbability_isProbabilityMeasure G (gs i) (ns i) hs
      (R.uniformRegularity.1 (gs i) (ns i) hs)
  obtain ⟨hE, _, _, _, hν, Q, hQ, hAll, hLaw, _hGap⟩ :=
    source_arbitrary_genus_actual_count_matching_and_spectrum
      G H A B W D R S RH b T AC Cuts MI RG gs ns c hc hgs hn
  let := hν
  have hEq : ∀ᶠ i in atTop, ∀ X j, orderedCriticalEnergy (Ξ i X) j = originalCriticalEnergy S X j :=
    hStable.mono fun i hi X j => source_orderedCriticalEnergy_eq_original A B W hGraph R S RH hi X j
  refine ⟨hE,hν,Q,hQ,?_,?_⟩
  · intro k
    have hCont : Continuous (fun ξ (j : Fin k) => orderedCriticalEnergy ξ j.val) :=
      continuous_pi fun j => continuous_orderedCriticalEnergy j.val
    have h := lawConverges_continuous_map _ _ _ _ hLaw _ hCont
    intro f
    apply (h f).congr'
    filter_upwards [hEq] with i hi
    apply integral_congr_ae
    exact Eventually.of_forall fun X => congrArg f (funext fun j => hi X j.val)
  · intro j
    have hCont := continuous_orderedCriticalEnergy j
    have h := lawConverges_rank_presence μ (fun i X => orderedCriticalEnergy (Ξ i X) j) Q
      (fun ξ => orderedCriticalEnergy ξ j) hProb
      (Eventually.of_forall fun i => hCont.measurable.comp
        (sourceActualPoint_measurable W hGraph R (gs i) (ns i))) hCont.measurable
      (orderedCriticalEnergy_ae_present c hc hE Q hAll j)
      (lawConverges_continuous_map _ _ _ _ hLaw _ hCont)
    apply h.congr'
    filter_upwards [hEq] with i hi
    simp only [hi,μ,originalCriticalEnergy_present]

end WP.V5.Task2.CriticalMoving.Wrappers
