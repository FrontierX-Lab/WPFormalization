import Papers.WP.Proof.Critical.ModelCountUI.Prefix
import Papers.WP.Proof.Critical.ModelCountUI.SmallWaist
import Papers.WP.Proof.Critical.PantsEnergy.Intensity

/-! Literal Z(t) laws under the SAME beta pushforward model; no PPP/moment
premise is added to the original normal geometric source context. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.ModelCountUI
open MeasureTheory Set Filter TopologicalSpace
open WP.Probability WP.RandomGeometry WP.External WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Stage1.PantsEnergy WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology NNReal ENNReal
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)

theorem original_literal_model_count_laws
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (c : ℝ) (hc : 0 < c) (n : ℕ→ℕ)
    (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c)) :
    ∃ hE : ModelEnergyRange,∃ hnu : IsFiniteMeasureOnCompacts (energyIntensity c hE),
      ∃ Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
        (let _ := hnu
         IsPoissonPointProcessLaw ActualOperator.LowEnergy (energyIntensity c hE) Q) ∧
        ∀ t : ActualOperator.LowEnergy,
          LawConverges (fun g => wpProbability G g (n g))
            (fun _ X => (pantsEnergyCount H X t.val:ℝ)) Q
            (fun ξ : PointMeasure ActualOperator.LowEnergy => (ξ.toMeasure (Iic t)).toReal) := by
  let : MetrizableSpace (PointMeasure ℝ≥0) := (pointMeasure_vague_metrizable_secondCountable ℝ≥0).1
  let : SecondCountableTopology (PointMeasure ℝ≥0) := (pointMeasure_vague_metrizable_secondCountable ℝ≥0).2
  obtain ⟨QN,QP,hQN,hQP,hweak⟩ :=
    WP.V5.Stage1.OriginalIntersections.original_critical_skeleton A T AC Cuts MI RG c hc n hn
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((surviving_critical_cusps_tendsto n c hc hn).eventually_ge_atTop 1)
  have hXi (g : ℕ) : AEMeasurable
      (fun X : G.Moduli g (n g) (fun _ => 0) => planarLengthPointMeasure H X 1 (by norm_num) 2)
      (wpProbability G g (n g)) := by
    apply CountReconstruction.nnreal_aemeasurable_of_prefix_counts
    intro b
    have he (X : G.Moduli g (n g) (fun _ => 0)) :
        (planarLengthPointMeasure H X 1 (by norm_num) 2).count ℝ≥0 (nnrealPrefixWindow b)=H.pantsCount X b := by
      apply Nat.cast_injective (R:=ℝ≥0∞)
      rw [← PointMeasure.count_spec]
      change (planarLengthPointMeasure H X 1 (by norm_num) 2).toMeasure (Iic b)=_
      rw [planarLengthPointMeasure_Iic]
      simp only [div_one]
      rfl
    simp_rw [he]
    exact (H.measurable_pantsCount (b:ℝ)).aemeasurable
  have hpLaw : LawConverges (fun g => wpProbability G g (n g))
      (fun _ X => planarLengthPointMeasure H X 1 (by norm_num) 2) QP id := by
    intro f
    let h := f.compContinuous (⟨Prod.snd,continuous_snd⟩ :
      ContinuousMap (PointMeasure ℝ≥0×PointMeasure ℝ≥0) (PointMeasure ℝ≥0))
    have ht := hweak h
    have hi : (∫p,h p ∂(QN:Measure (PointMeasure ℝ≥0)).prod QP)=∫ξ,f ξ ∂QP := by
      have hm : Measure.map Prod.snd ((QN:Measure (PointMeasure ℝ≥0)).prod QP)=
          (QP:Measure (PointMeasure ℝ≥0)) := by simp
      calc
        _ = ∫ξ,f ξ ∂Measure.map Prod.snd ((QN:Measure (PointMeasure ℝ≥0)).prod QP) :=
          (integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable).symm
        _ = _ := congrArg (fun mu => ∫ξ,f ξ ∂mu) hm
    change Tendsto (fun g => ∫X,f (planarLengthPointMeasure H X 1 (by norm_num) 2)
      ∂wpProbability G g (n g)) atTop (𝓝 (∫p,h p ∂(QN:Measure (PointMeasure ℝ≥0)).prod QP)) at ht
    rw [hi] at ht
    exact ht
  let hE : ModelEnergyRange := modelEnergy_range
  let hnu := original_energyIntensity_finiteOnCompacts c hE
  let : LocallyCompactSpace ActualOperator.LowEnergy := energyHomeomorph.locallyCompactSpace_iff.mp inferInstance
  refine ⟨hE,hnu,energyPointLaw QP,?_,?_⟩
  · have hp := energyPointLaw_isPoisson (criticalPantsLengthIntensity c) QP hQP
    change IsPoissonPointProcessLaw ActualOperator.LowEnergy (pushedWaistIntensity c) (energyPointLaw QP) at hp
    dsimp only
    intro d B hd
    have hr := congrArg (fun nu : Measure ActualOperator.LowEnergy =>
      fun i : Fin d => (nu (B i).carrier).toNNReal) (pushedWaistIntensity_eq_original c hE)
    change windowRates ActualOperator.LowEnergy (pushedWaistIntensity c) B=
      windowRates ActualOperator.LowEnergy (energyIntensity c hE) B at hr
    rw [← hr]
    exact hp d B hd
  · intro t
    let S := energyHomeomorph.symm t
    have hl := prefix_law_of_actual_point_law _ _ hprob (Eventually.of_forall hXi)
      (criticalPantsLengthIntensity c) QP hQP hpLaw S (measure_singleton S)
    have he (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) :
        prefixReal S (planarLengthPointMeasure H X 1 (by norm_num) 2)=(pantsEnergyCount H X t.val:ℝ) := by
      have hcN : H.pantsCount X S=pantsEnergyCount H X t.val := by
        apply Nat.cast_injective (R:=ℝ≥0∞)
        exact (pantsEnergyPointMeasure_prefix H X t).symm.trans (pantsEnergyPointMeasure_count H X t)
      change ((planarLengthPointMeasure H X 1 (by norm_num) 2).toMeasure (Iic S)).toReal=_
      rw [planarLengthPointMeasure_Iic]
      simp only [div_one]
      change (H.pantsCount X S:ℝ≥0∞).toReal=_
      rw [hcN,ENNReal.toReal_natCast]
    intro f
    have ht := hl f
    simp_rw [he] at ht
    have hi : (∫ξ,f (prefixReal S ξ) ∂QP)=
        ∫ξ : PointMeasure ActualOperator.LowEnergy,f ((ξ.toMeasure (Iic t)).toReal) ∂(energyPointLaw QP) := by
      have hm : Measurable (fun ξ : PointMeasure ActualOperator.LowEnergy => f ((ξ.toMeasure (Iic t)).toReal)) :=
        f.continuous.measurable.comp (pointMeasure_borel_eval_measurable measurableSet_Iic).ennreal_toReal
      change _=∫ξ,f ((ξ.toMeasure (Iic t)).toReal) ∂Measure.map energyPointMeasure (QP:Measure (PointMeasure ℝ≥0))
      rw [integral_map energyPointMeasure_continuous.measurable.aemeasurable hm.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [] with ξ
      congr 2
      change _=(Measure.map energyHomeomorph ξ.toMeasure (Iic t)).toReal
      rw [energyHomeomorph.measurableEmbedding.map_apply,energyHomeomorph_preimage_prefix]
      rfl
    rw [hi] at ht
    exact ht
end WP.V5.Stage1.ModelCountUI
