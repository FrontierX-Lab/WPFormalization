import Papers.WP.Proof.Spectral.Huang.ActualEta.Unweight

/-! The literal full physical pushforward, with finite tails away from1.
Its total mass need not be finite, and no value is inserted at waist0. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ActualEta
open MeasureTheory Set Complex Filter CriticalCountProof CriticalMeanProof CriticalMeanSource
open WP.V5.Task2.CriticalMoving ModelDistribution NormalQuadraticWaist FunnelLaplace
open scoped _root_.Topology ENNReal

lemma physical_model_multiplier_eq_map (b : HuangBump) :
    physicalModelMultiplierMeasure b=physicalWaistWeightMeasure.map (modelPoint b) := by
  unfold physicalModelMultiplierMeasure
  congr 1
  funext s
  exact (model_point_eq_exceptional_multiplier b s).symm

lemma physical_model_integral (b : HuangBump) (phi : ℝ → ℝ) (hphi : Continuous phi) :
    (∫ x : ℝ, phi x ∂physicalModelMultiplierMeasure b) =
      ∫ s : ℝ in Ioi 0, waistWeight s*phi (modelPoint b s) := by
  rw [physical_model_multiplier_eq_map,
    integral_map (model_point_continuous b).measurable.aemeasurable hphi.aestronglyMeasurable]
  unfold physicalWaistWeightMeasure
  change (∫ s : ℝ, phi (modelPoint b s) ∂(volume.restrict (Ioi 0)).withDensity
    (fun s => ENNReal.ofReal (waistWeight s))) = _
  rw [integral_withDensity_eq_integral_toReal_smul waistWeight_continuous.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [ENNReal.toReal_ofReal (waistWeight_nonneg hs.le),smul_eq_mul]

lemma physical_model_integral_finite_cutoff (b : HuangBump) (phi : ℝ → ℝ) (hphi : Continuous phi)
    (q S : ℝ) (hphiS : tsupport phi ⊆ Ioi q) (htail : ∀ s : ℝ, S ≤ s → modelPoint b s < q) :
    (∫ x : ℝ, phi x ∂physicalModelMultiplierMeasure b) =
      ∫ s : ℝ in Ioc 0 S, waistWeight s*phi (modelPoint b s) := by
  rw [physical_model_integral b phi hphi]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro s hs
  have hsS : S ≤ s := by
    by_contra hh
    exact hs.2 ⟨hs.1,(lt_of_not_ge hh).le⟩
  have hn : modelPoint b s ∉ tsupport phi := fun h => not_lt_of_ge (hphiS h).le (htail s hsS)
  rw [image_eq_zero_of_notMem_tsupport hn,mul_zero]

lemma physical_waist_finite_prefix (S : ℝ) : physicalWaistWeightMeasure (Ioc 0 S) < ⊤ := by
  let mu : Measure ℝ := (volume.restrict (Ioc 0 S)).withDensity (fun s => ENNReal.ofReal (waistWeight s))
  have hf : IntegrableOn waistWeight (Ioc 0 S) :=
    waistWeight_continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 S)] waistWeight := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact waistWeight_nonneg hs.1.le
  let : IsFiniteMeasure mu := isFiniteMeasure_withDensity
    ((hasFiniteIntegral_iff_ofReal hn).mp hf.hasFiniteIntegral).ne
  have he : physicalWaistWeightMeasure.restrict (Ioc 0 S)=mu := by
    rw [physicalWaistWeightMeasure,restrict_withDensity measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc]
    have hi : Ioc (0 : ℝ) S ∩ Ioi 0=Ioc 0 S := inter_eq_left.mpr Ioc_subset_Ioi_self
    rw [hi]
    rfl
  rw [← Measure.restrict_apply_univ,he]
  exact measure_lt_top mu univ

lemma physical_model_tail_lt_top (b : HuangBump) (q : ℝ) (hq : 1 < q) :
    physicalModelMultiplierMeasure b (Ioi q) < ⊤ := by
  obtain ⟨S,_hS,htail⟩ := model_tail_below b q hq
  rw [physical_model_multiplier_eq_map,
    Measure.map_apply (model_point_continuous b).measurable measurableSet_Ioi]
  have hsub : (modelPoint b) ⁻¹' Ioi q ⊆ Ioc 0 S ∪ (Ioi (0 : ℝ))ᶜ := by
    intro s hs
    by_cases hs0 : 0 < s
    · left
      refine ⟨hs0,?_⟩
      by_contra hn
      exact not_lt_of_ge (htail s (le_of_lt (lt_of_not_ge hn))).le hs
    · exact Or.inr hs0
  have hzero : physicalWaistWeightMeasure ((Ioi (0 : ℝ))ᶜ)=0 := by
    apply withDensity_absolutelyContinuous _ _
    rw [Measure.restrict_apply measurableSet_Ioi.compl,compl_inter_self,measure_empty]
  calc
    _ ≤ physicalWaistWeightMeasure (Ioc 0 S)+physicalWaistWeightMeasure ((Ioi (0 : ℝ))ᶜ) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ = physicalWaistWeightMeasure (Ioc 0 S) := by rw [hzero,add_zero]
    _ < ⊤ := physical_waist_finite_prefix S

lemma physical_model_outside_aboveOne (b : HuangBump) :
    physicalModelMultiplierMeasure b ((Ioi (1 : ℝ))ᶜ)=0 := by
  rw [physical_model_multiplier_eq_map,
    Measure.map_apply (model_point_continuous b).measurable measurableSet_Ioi.compl]
  apply withDensity_absolutelyContinuous _ _
  rw [Measure.restrict_apply ((model_point_continuous b).measurable (measurableSet_Ioi.compl))]
  have he : (modelPoint b ⁻¹' (Ioi (1 : ℝ))ᶜ) ∩ Ioi 0=∅ := by
    ext s
    simp only [mem_inter_iff,mem_preimage,mem_compl_iff,mem_Ioi,mem_empty_iff_false,iff_false]
    intro hs
    exact hs.1 (model_point_physical b s hs.2).1
  rw [he,measure_empty]

lemma physical_model_no_upper_atom (b : HuangBump) :
    physicalModelMultiplierMeasure b {huangMultiplierA b}=0 := by
  rw [physical_model_multiplier_eq_map,
    Measure.map_apply (model_point_continuous b).measurable (measurableSet_singleton _)]
  apply withDensity_absolutelyContinuous _ _
  rw [Measure.restrict_apply ((measurableSet_singleton _).preimage (model_point_continuous b).measurable)]
  have he : (modelPoint b ⁻¹' {huangMultiplierA b}) ∩ Ioi 0=∅ := by
    ext s
    simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,mem_Ioi,mem_empty_iff_false,iff_false]
    intro hs
    exact (ne_of_lt (model_point_physical b s hs.2).2) hs.1
  rw [he,measure_empty]

end WP.V5.Spectral.ActualEta
