import Papers.WP.Proof.Critical.PantsEnergy.Mapping
import Papers.WP.Proof.Critical.OriginalIntersections.Whole
import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.EnergyCount

/-! The actual physical two-cusp-waist point measure, transported by the
literal beta, has the pushed-forward PPP limit. No spectral law is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.PantsEnergy
open Set Filter MeasureTheory WP.Probability WP.RandomGeometry WP.External WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.GoodPantsLowerCount WP.V5.Stage1.LocalizedLowerCount
open scoped _root_.Topology NNReal ENNReal
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ}

def pantsEnergyPointMeasure (X : G.Moduli g n (fun _ => 0)) :
    PointMeasure ActualOperator.LowEnergy :=
  energyPointMeasure (planarLengthPointMeasure H X 1 (by norm_num) 2)

lemma pantsEnergyPointMeasure_prefix (X : G.Moduli g n (fun _ => 0))
    (t : ActualOperator.LowEnergy) :
    (pantsEnergyPointMeasure H X).toMeasure (Iic t)=
      (H.pantsCount X (energyHomeomorph.symm t) : ℝ≥0∞) := by
  change (Measure.map energyHomeomorph
    (planarLengthPointMeasure H X 1 (by norm_num) 2).toMeasure) (Iic t)=_
  rw [energyHomeomorph.measurableEmbedding.map_apply,energyHomeomorph_preimage_prefix,
    planarLengthPointMeasure_Iic]
  simp only [div_one]
  rfl

lemma pantsEnergyCount_nonpositive (X : G.Moduli g n (fun _ => 0))
    (a : ℝ) (ha : a ≤ 0) : pantsEnergyCount H X a=0 := by
  have he : {γ : H.Primitive g n X // modelEnergy (H.length γ) ≤ a ∧
      ∃U : Finset (Fin n),H.planarSide γ=some U ∧ U.card=2} → False :=
    fun γ => (not_lt_of_ge (γ.property.1.trans ha))
      (modelEnergy_positive _ (H.length_pos _))
  let _ : IsEmpty {γ : H.Primitive g n X // modelEnergy (H.length γ) ≤ a ∧
      ∃U : Finset (Fin n),H.planarSide γ=some U ∧ U.card=2} := ⟨he⟩
  exact Nat.card_of_isEmpty

lemma pantsEnergyPointMeasure_count (X : G.Moduli g n (fun _ => 0))
    (t : ActualOperator.LowEnergy) :
    (pantsEnergyPointMeasure H X).toMeasure (Iic t)=
      (pantsEnergyCount H X t.val : ℝ≥0∞) := by
  rw [pantsEnergyPointMeasure_prefix]
  congr 1
  symm
  apply pantsEnergyCount_eq_prefix H X t.val (energyHomeomorph.symm t)
  intro s hs
  have he : modelEnergy s=(energyHomeomorph ⟨s,hs⟩).val := rfl
  rw [he]
  exact energyOrderIso.le_symm_apply.symm

lemma pantsEnergyPointMeasure_zero (X : G.Moduli g n (fun _ => 0)) :
    (pantsEnergyPointMeasure H X).toMeasure {⟨0,by norm_num⟩}=0 := by
  have he : ({⟨0,by norm_num⟩} : Set ActualOperator.LowEnergy)=Iic ⟨0,by norm_num⟩ := by
    ext t
    simp only [mem_singleton_iff,mem_Iic]
    exact ⟨fun h => h ▸ le_rfl,fun h => Subtype.ext (le_antisymm h t.property.1)⟩
  rw [he,pantsEnergyPointMeasure_count,pantsEnergyCount_nonpositive H X 0 le_rfl]
  simp only [Nat.cast_zero]

lemma pantsEnergyCount_measurable_below_quarter (a : ℝ) (ha : a<1/4) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => pantsEnergyCount H X a) := by
  by_cases h : 0<a
  · exact pantsEnergyCount_measurable H a h ha
  · have he : (fun X : G.Moduli g n (fun _ => 0) => pantsEnergyCount H X a)=
        fun _ => 0 := funext (fun X => pantsEnergyCount_nonpositive H X a (le_of_not_gt h))
    rw [he]
    exact measurable_const

def pushedWaistIntensity (c : ℝ) : Measure ActualOperator.LowEnergy :=
  (criticalPantsLengthIntensity c).map energyHomeomorph

instance pushedWaistIntensity_finiteOnCompacts (c : ℝ) :
    IsFiniteMeasureOnCompacts (pushedWaistIntensity c) :=
  energyPush_finiteOnCompacts _

lemma pushedWaistIntensity_nullSingleton (c : ℝ) :
    NullSingletonClass (pushedWaistIntensity c) := by
  constructor
  intro t
  change (Measure.map energyHomeomorph (criticalPantsLengthIntensity c)) {t}=0
  rw [energyHomeomorph.measurableEmbedding.map_apply]
  have he : energyHomeomorph ⁻¹' {t}={energyHomeomorph.symm t} := by
    ext s
    exact energyHomeomorph.toEquiv.eq_symm_apply.symm
  rw [he,measure_singleton]

theorem original_waist_energy_process_limit
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (c : ℝ) (hc : 0<c) (n : ℕ→ℕ)
    (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c)) :
    ∃ Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
      IsPoissonPointProcessLaw ActualOperator.LowEnergy (pushedWaistIntensity c) Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun _ X => pantsEnergyPointMeasure H X) Q id := by
  obtain ⟨QN,QP,_hQN,hQP,hweak⟩ :=
    WP.V5.Stage1.OriginalIntersections.original_critical_skeleton A T AC Cuts MI RG c hc n hn
  refine ⟨energyPointLaw QP,energyPointLaw_isPoisson _ QP hQP,?_⟩
  intro f
  let h : BoundedContinuousFunction
      (PointMeasure ℝ≥0 × PointMeasure ℝ≥0) ℝ :=
    f.compContinuous ⟨fun p => energyPointMeasure p.2,
      energyPointMeasure_continuous.comp continuous_snd⟩
  have ht := hweak h
  have hi : (∫ p, h p ∂(QN : Measure (PointMeasure ℝ≥0)).prod QP)=
      ∫ ξ,f ξ ∂(energyPointLaw QP : Measure (PointMeasure ActualOperator.LowEnergy)) := by
    change (∫ p,f (energyPointMeasure p.2) ∂(QN : Measure (PointMeasure ℝ≥0)).prod QP)=
      ∫ ξ,f ξ ∂(Measure.map energyPointMeasure (QP : Measure (PointMeasure ℝ≥0)))
    rw [integral_map energyPointMeasure_continuous.measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
    have hm : Measure.map Prod.snd ((QN : Measure (PointMeasure ℝ≥0)).prod QP)=
        (QP : Measure (PointMeasure ℝ≥0)) := by simp
    calc
      _ = ∫ ξ,f (energyPointMeasure ξ) ∂Measure.map Prod.snd
          ((QN : Measure (PointMeasure ℝ≥0)).prod QP) :=
        (integral_map measurable_snd.aemeasurable
          (f.continuous.comp energyPointMeasure_continuous).aestronglyMeasurable).symm
      _ = _ := congrArg (fun μ => ∫ ξ,f (energyPointMeasure ξ) ∂μ) hm
  change Tendsto (fun g => ∫ X,f (pantsEnergyPointMeasure H X) ∂wpProbability G g (n g))
    atTop (𝓝 (∫ p,h p ∂(QN : Measure (PointMeasure ℝ≥0)).prod QP)) at ht
  rw [hi] at ht
  exact ht

end WP.V5.Stage1.PantsEnergy
