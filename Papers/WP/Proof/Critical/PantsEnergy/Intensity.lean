import Papers.WP.Proof.Critical.PantsEnergy.Process

/-! Identification with the ORIGINAL positive-waist pushforward intensity,
including its zero-endpoint mass. No density or Jacobian is guessed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.PantsEnergy
open Set MeasureTheory WP.Probability WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.Next WP.V5.Stage1.GoodPantsLowerCount
open scoped _root_.Topology NNReal ENNReal

lemma waistToEnergy_continuous (hE : ModelEnergyRange) : Continuous (waistToEnergy hE) := by
  have hc : Continuous (fun s : Waist => (⟨s.val,s.property.le⟩ : ℝ≥0)) :=
    continuous_subtype_val.subtype_mk _
  have he : waistToEnergy hE=(fun s : Waist => energyHomeomorph ⟨s.val,s.property.le⟩) := by
    funext s
    apply Subtype.ext
    rfl
  rw [he]
  exact energyHomeomorph.continuous.comp hc

lemma pushedWaistIntensity_eq_original (c : ℝ) (hE : ModelEnergyRange) :
    pushedWaistIntensity c=energyIntensity c hE := by
  ext B hB
  let A : Set ℝ≥0 := energyHomeomorph ⁻¹' B
  let C : Set Waist := waistToEnergy hE ⁻¹' B
  have hA : MeasurableSet A := hB.preimage energyHomeomorph.continuous.measurable
  have hC : MeasurableSet C := hB.preimage (waistToEnergy_continuous hE).measurable
  have hiA : MeasurableSet (NNReal.toReal '' A) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hA
  have hsub : NNReal.toReal '' A ⊆ Ici (0:ℝ) := by
    rintro _ ⟨s,_hs,rfl⟩
    exact s.property
  change ((criticalPantsLengthIntensity c).map energyHomeomorph) B=
    ((waistIntensity c).map (waistToEnergy hE)) B
  rw [energyHomeomorph.measurableEmbedding.map_apply,
    Measure.map_apply (waistToEnergy_continuous hE).measurable hB]
  change criticalPantsLengthIntensity c A=waistIntensity c C
  rw [criticalPantsLengthIntensity,nonnegativeIntensity_apply]
  change ((volume.restrict (Ici (0:ℝ))).withDensity
    (fun s => ENNReal.ofReal (c^2/(8*Real.pi^2)*Real.sinh (s/2)))) (NNReal.toReal '' A)=_
  rw [withDensity_apply _ hiA,Measure.restrict_restrict hiA,inter_eq_left.mpr hsub]
  change (∫⁻ s in NNReal.toReal '' A,ENNReal.ofReal
    (c^2/(8*Real.pi^2)*Real.sinh (s/2)) ∂volume)=
    ((volume.comap (fun s : Waist => s.val)).withDensity
      (fun s => ENNReal.ofReal (c^2/(8*Real.pi^2)*Real.sinh (s.val/2)))) C
  rw [withDensity_apply _ hC]
  have hsubint := setLIntegral_subtype (μ := (volume : Measure ℝ))
    (s := Ioi (0:ℝ)) measurableSet_Ioi C
    (fun s => ENNReal.ofReal (c^2/(8*Real.pi^2)*Real.sinh (s/2)))
  change (∫⁻s : Waist in C,ENNReal.ofReal (c^2/(8*Real.pi^2)*Real.sinh (s.val/2))
    ∂(volume.comap (fun s : Waist => s.val)))=_ at hsubint
  rw [hsubint]
  apply setLIntegral_congr
  have hn : ∀ᵐ s : ℝ ∂volume,s ≠ 0 := by
    apply ae_iff.mpr
    have he : {s : ℝ | ¬s ≠ 0}={0} := Set.ext (fun _ => not_not)
    rw [he,measure_singleton]
  filter_upwards [hn] with s hs
  apply propext
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t.val,lt_of_le_of_ne t.property hs.symm⟩,ht,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t.val,t.property.le⟩,ht,rfl⟩

lemma original_energyIntensity_finiteOnCompacts (c : ℝ) (hE : ModelEnergyRange) :
    IsFiniteMeasureOnCompacts (energyIntensity c hE) := by
  rw [← pushedWaistIntensity_eq_original c hE]
  infer_instance

lemma original_energyIntensity_nullSingleton (c : ℝ) (hE : ModelEnergyRange) :
    NullSingletonClass (energyIntensity c hE) := by
  rw [← pushedWaistIntensity_eq_original c hE]
  exact pushedWaistIntensity_nullSingleton c

end WP.V5.Stage1.PantsEnergy
