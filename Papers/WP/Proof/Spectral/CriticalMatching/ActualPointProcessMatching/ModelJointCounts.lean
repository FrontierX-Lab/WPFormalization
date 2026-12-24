import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.ModelCountContinuity
import Papers.WP.Proof.Critical.PantsEnergy.Intensity
import Papers.WP.Proof.Critical.PantsEnergy.Process
import Papers.WP.Proof.Probability.AlmostSureContinuousMapping
import Papers.WP.Proof.Probability.PoissonNullWindows

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.ActualPointProcessMatching
open Set Filter MeasureTheory WP.Probability WP.RandomGeometry WP.External WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Stage1.PantsEnergy WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology NNReal ENNReal
local instance : LocallyCompactSpace ActualOperator.LowEnergy := isLocallyClosed_Ico.locallyCompactSpace

lemma physical_waist_prefix_count {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    (H:HyperbolicCurveGeometry.{u,v,w} G){g n:ℕ}(X:G.Moduli g n (fun _=>0))(S:ℝ≥0) :
    (planarLengthPointMeasure H X 1 (by norm_num) 2).count ℝ≥0 (nnrealPrefixWindow S)=
      H.pantsCount X S := by
  apply Nat.cast_injective (R:=ENNReal)
  rw [←PointMeasure.count_spec]
  change (planarLengthPointMeasure H X 1 (by norm_num) 2).toMeasure (Iic S)=_
  rw [planarLengthPointMeasure_Iic]
  simp only [div_one]
  rfl

/-- Genuine JOINT model count laws from the actual physical waist-process
limit. No family of marginal laws is mistaken for a joint law. -/
theorem original_joint_literal_model_count_laws {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    (H:HyperbolicCurveGeometry.{u,v,w} G)(A:AmbientRealization H)
    (T:MulticurveTopology.{u,v,w,z} G H)(AC:AmbientCurveCompatibility A T)
    (Cuts:ActualCutRealizationData A T AC.complete_domain)(MI:MirzakhaniIntegration G H T)
    (RG:MulticurveRestrictionGeometry G H T)(hE:ModelEnergyRange)
    (c:ℝ)(hc:0<c)(n:ℕ→ℕ)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c)) :
    ∃ hnu:IsFiniteMeasureOnCompacts (energyIntensity c hE),
      ∃ Q:ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
        (let _:=hnu;IsPoissonPointProcessLaw ActualOperator.LowEnergy (energyIntensity c hE) Q) ∧
        ∀(d:ℕ)(t:Fin d→Ioo (0:ℝ) (1/4)),
          LawConverges (fun g=>wpProbability G g (n g))
            (fun _ X i=>pantsEnergyCount H X (t i).val) Q
            (fun (ξ:PointMeasure ActualOperator.LowEnergy) i=>ξ.count ActualOperator.LowEnergy
              (ModelGap.lowPrefixWindow (t i).val (t i).property.2)) := by
  let : TopologicalSpace.MetrizableSpace (PointMeasure ℝ≥0):=(pointMeasure_vague_metrizable_secondCountable ℝ≥0).1
  let : SecondCountableTopology (PointMeasure ℝ≥0):=(pointMeasure_vague_metrizable_secondCountable ℝ≥0).2
  obtain ⟨QN,QP,_hQN,hQP,hweak⟩:=OriginalIntersections.original_critical_skeleton A T AC Cuts MI RG c hc n hn
  have hprob:=WP.Spectral.wpProbability_eventually_probability P G n
    ((surviving_critical_cusps_tendsto n c hc hn).eventually_ge_atTop 1)
  have hXi(g:ℕ):AEMeasurable
      (fun X:G.Moduli g (n g) (fun _=>0)=>planarLengthPointMeasure H X 1 (by norm_num) 2)
      (wpProbability G g (n g)):=by
    apply CountReconstruction.nnreal_aemeasurable_of_prefix_counts
    intro S
    simp_rw [physical_waist_prefix_count]
    exact (H.measurable_pantsCount (S:ℝ)).aemeasurable
  have hPLaw:LawConverges (fun g=>wpProbability G g (n g))
      (fun _ X=>planarLengthPointMeasure H X 1 (by norm_num) 2) QP id:=by
    intro f
    let h:=f.compContinuous (⟨Prod.snd,continuous_snd⟩:
      ContinuousMap (PointMeasure ℝ≥0×PointMeasure ℝ≥0) (PointMeasure ℝ≥0))
    have hi:(∫p,h p ∂(QN:Measure (PointMeasure ℝ≥0)).prod QP)=∫ξ,f ξ ∂QP:=by
      have hm:Measure.map Prod.snd ((QN:Measure (PointMeasure ℝ≥0)).prod QP)=(QP:Measure (PointMeasure ℝ≥0)):=by simp
      calc
        _ = ∫ξ,f ξ ∂Measure.map Prod.snd ((QN:Measure (PointMeasure ℝ≥0)).prod QP):=
          (integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable).symm
        _ = _:=congrArg (fun μ=>∫ξ,f ξ ∂μ) hm
    have ht:=hweak h
    change Tendsto (fun g=>∫X,f (planarLengthPointMeasure H X 1 (by norm_num) 2)
      ∂wpProbability G g (n g)) atTop (𝓝 (∫p,h p ∂(QN:Measure (PointMeasure ℝ≥0)).prod QP)) at ht
    rwa [hi] at ht
  let hnu:=original_energyIntensity_finiteOnCompacts c hE
  refine ⟨hnu,energyPointLaw QP,?_,?_⟩
  · let _:=hnu
    have hp:=energyPointLaw_isPoisson (criticalPantsLengthIntensity c) QP hQP
    change IsPoissonPointProcessLaw ActualOperator.LowEnergy (pushedWaistIntensity c) (energyPointLaw QP) at hp
    dsimp only
    intro e B hd
    have hr:=congrArg (fun ν:Measure ActualOperator.LowEnergy=>fun i:Fin e=>(ν (B i).carrier).toNNReal)
      (pushedWaistIntensity_eq_original c hE)
    change windowRates ActualOperator.LowEnergy (pushedWaistIntensity c) B=
      windowRates ActualOperator.LowEnergy (energyIntensity c hE) B at hr
    rw [←hr]
    exact hp e B hd
  · intro d t
    let S:Fin d→ℝ≥0:=fun i=>energyHomeomorph.symm ⟨(t i).val,⟨(t i).property.1.le,(t i).property.2⟩⟩
    let fcount:PointMeasure ℝ≥0→Fin d→ℕ:=fun ξ i=>ξ.count ℝ≥0 (nnrealPrefixWindow (S i))
    have hfc:Measurable fcount:=Measurable.of_eval (fun i=>pointMeasure_vague_count_measurable _)
    have hcont:∀ᵐξ ∂(QP:Measure (PointMeasure ℝ≥0)),ContinuousAt fcount ξ:=by
      have hall:∀ᵐξ ∂(QP:Measure (PointMeasure ℝ≥0)),∀i:Fin d,ξ.toMeasure {S i}=0:=
        (ae_all_iff).2 (fun i=>poisson_pointMeasure_no_atom_at (criticalPantsLengthIntensity c) QP hQP (S i) (measure_singleton _))
      filter_upwards [hall] with ξ hξ
      exact finite_prefix_counts_continuousAt S ξ hξ
    have hcmt:=lawConverges_comp_of_eventually_ae_continuous
      (fun g=>wpProbability G g (n g)) (fun _ X=>planarLengthPointMeasure H X 1 (by norm_num) 2)
      (QP:Measure (PointMeasure ℝ≥0)) id fcount hprob (Eventually.of_forall hXi) aemeasurable_id hfc
        (by simpa only [id_eq] using hcont) hPLaw
    have he(g:ℕ)(X:G.Moduli g (n g) (fun _=>0)):fcount (planarLengthPointMeasure H X 1 (by norm_num) 2)=
        fun i=>pantsEnergyCount H X (t i).val:=by
      funext i
      rw [show fcount (planarLengthPointMeasure H X 1 (by norm_num) 2) i=
        H.pantsCount X (S i) from physical_waist_prefix_count H X (S i)]
      apply Nat.cast_injective (R:=ENNReal)
      exact (pantsEnergyPointMeasure_prefix H X ⟨(t i).val,⟨(t i).property.1.le,(t i).property.2⟩⟩).symm.trans
        (pantsEnergyPointMeasure_count H X ⟨(t i).val,⟨(t i).property.1.le,(t i).property.2⟩⟩)
    intro f
    have ht:=hcmt f
    simp only [id_eq] at ht
    simp_rw [he] at ht
    have hi:(∫ξ,f (fcount ξ) ∂QP)=
        ∫ξ:PointMeasure ActualOperator.LowEnergy,f (fun i=>ξ.count ActualOperator.LowEnergy
          (ModelGap.lowPrefixWindow (t i).val (t i).property.2)) ∂(energyPointLaw QP):=by
      have hm:Measurable (fun ξ:PointMeasure ActualOperator.LowEnergy=>
          f (fun i=>ξ.count ActualOperator.LowEnergy (ModelGap.lowPrefixWindow (t i).val (t i).property.2))):=
        f.continuous.measurable.comp (Measurable.of_eval (fun i=>pointMeasure_vague_count_measurable _))
      change _=∫ξ,f (fun i=>ξ.count ActualOperator.LowEnergy
        (ModelGap.lowPrefixWindow (t i).val (t i).property.2)) ∂Measure.map energyPointMeasure (QP:Measure (PointMeasure ℝ≥0))
      rw [integral_map energyPointMeasure_continuous.measurable.aemeasurable hm.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [] with ξ
      congr 1
      funext i
      symm
      apply Nat.cast_injective (R:=ENNReal)
      rw [←PointMeasure.count_spec,←PointMeasure.count_spec]
      change Measure.map energyHomeomorph ξ.toMeasure
        (Iic (⟨(t i).val,⟨(t i).property.1.le,(t i).property.2⟩⟩:ActualOperator.LowEnergy))=
          ξ.toMeasure (Iic (energyHomeomorph.symm
            ⟨(t i).val,⟨(t i).property.1.le,(t i).property.2⟩⟩))
      rw [energyHomeomorph.measurableEmbedding.map_apply,energyHomeomorph_preimage_prefix]
    rw [hi] at ht
    exact ht

end WP.V5.Stage1.ActualPointProcessMatching
