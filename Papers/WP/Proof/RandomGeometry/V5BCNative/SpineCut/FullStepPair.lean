import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineCut.StationaryHalves
import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalDictionary.OrderedPrefixKernel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Two consecutive complete steps, including both orientations and every
finite side tree. Only the observed continuation type is projected. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace WP.V5.Brownian.SpineCut
open BC.Common BC.Common.Followup SpineKernel TerminalDictionary

def stepType (s : SpineStep) : SpineType := validAngle (continuationType s)
lemma measurable_stepType : Measurable stepType :=
  measurable_validAngle.comp measurable_snd.fst.snd

lemma actualStep_type_map (θ : SpineType) :
    (actualStepKernel θ).map stepType=actualSpineKernel θ := by
  change ((spineStepMeasure θ.val).map (validAngle ∘ continuationType))=_
  have hm : Measurable continuationType := measurable_snd.fst.snd
  rw [←Measure.map_map measurable_validAngle hm,
    step_transition_map,←actualSpineKernel_map θ,
    Measure.map_map measurable_validAngle measurable_subtype_coe]
  have he : (validAngle ∘ (Subtype.val : SpineType→ℝ))=id := by
    funext t
    exact validAngle_of_valid t.val t.property
  rw [he,Measure.map_id]

lemma actualStep_type_event (θ : SpineType) (A : Set SpineType) (hA : MeasurableSet A) :
    actualStepKernel θ {s | stepType s∈A}=actualSpineKernel θ A := by
  have h:=congrArg (fun μ : Measure SpineType=>μ A) (actualStep_type_map θ)
  rwa [Measure.map_apply measurable_stepType hA] at h

def nextStepKernel : Kernel SpineStep SpineStep :=
  actualStepKernel.comap stepType measurable_stepType
instance nextStepKernel_markov : IsMarkovKernel nextStepKernel := by
  unfold nextStepKernel
  infer_instance

def pairLaw (θ : SpineType) : Measure (SpineStep×SpineStep) :=
  actualStepKernel θ ⊗ₘ nextStepKernel
instance pairLaw_probability (θ : SpineType) : IsProbabilityMeasure (pairLaw θ) := by
  unfold pairLaw
  infer_instance

def goodPair : Set (SpineStep×SpineStep) :=
  {st | stepType st.1∈lowTypes ∧ stepType st.2∈highTypes}
lemma measurableSet_goodPair : MeasurableSet goodPair :=
  (measurableSet_lowTypes.preimage (measurable_stepType.comp measurable_fst)).inter
    (measurableSet_highTypes.preimage (measurable_stepType.comp measurable_snd))

lemma pairLaw_good_apply (θ : SpineType) : pairLaw θ goodPair=
    ∫⁻ s,{s | stepType s∈lowTypes}.indicator
      (fun s=>actualSpineKernel (stepType s) highTypes) s ∂actualStepKernel θ := by
  rw [pairLaw,Measure.compProd_apply measurableSet_goodPair]
  apply lintegral_congr
  intro s
  rw [nextStepKernel,Kernel.comap_apply]
  change actualStepKernel (stepType s) {t | (s,t)∈goodPair}=_
  by_cases hs : stepType s∈lowTypes
  · rw [indicator_of_mem (show s∈{s | stepType s∈lowTypes} from hs)]
    have he : {t | (s,t)∈goodPair}={t | stepType t∈highTypes} := by
      ext t
      simp only [goodPair,mem_ofPred_eq,hs,true_and]
    rw [he,actualStep_type_event _ _ measurableSet_highTypes]
  · rw [indicator_of_notMem (show s∉{s | stepType s∈lowTypes} from hs)]
    have he : {t | (s,t)∈goodPair}=∅ := by
      ext t
      simp only [goodPair,mem_ofPred_eq,hs,false_and,mem_empty_iff_false]
    rw [he,measure_empty]

/-- A uniform strictly positive success probability, derived on the actual
full two-step law. No abstract Bernoulli or conditional law is an input. -/
theorem actual_pair_bad_bound : ∃ q : ℝ,0≤q ∧ q<1 ∧
    ∀ θ : SpineType,pairLaw θ goodPairᶜ≤ENNReal.ofReal q := by
  obtain ⟨ε,hε,hε1,hminor⟩:=actualSpineKernel_doeblin
  let α : ℝ≥0∞:=ENNReal.ofReal ε*actualStationaryMeasure lowTypes
  let β : ℝ≥0∞:=ENNReal.ofReal ε*actualStationaryMeasure highTypes
  have hloPos:=stationary_low_pos
  have hhiPos:=stationary_high_pos
  have hα : 0<α := by dsimp [α]; positivity
  have hβ : 0<β := by dsimp [β]; positivity
  have hαtop : α≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hβtop : β≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hLo (θ : SpineType) : α≤actualSpineKernel θ lowTypes := by
    simpa only [Measure.smul_apply,smul_eq_mul] using
      Measure.le_iff.mp (hminor θ) lowTypes measurableSet_lowTypes
  have hHi (θ : SpineType) : β≤actualSpineKernel θ highTypes := by
    simpa only [Measure.smul_apply,smul_eq_mul] using
      Measure.le_iff.mp (hminor θ) highTypes measurableSet_highTypes
  have hsucc (θ : SpineType) : α*β≤pairLaw θ goodPair := by
    rw [pairLaw_good_apply]
    calc
      _ ≤ actualSpineKernel θ lowTypes*β := mul_le_mul_of_nonneg_right (hLo θ) (by positivity)
      _ = ∫⁻ s,{s | stepType s∈lowTypes}.indicator (fun _=>β) s ∂actualStepKernel θ := by
        have hm : MeasurableSet {s | stepType s∈lowTypes} :=
          measurableSet_lowTypes.preimage measurable_stepType
        rw [lintegral_indicator hm,
          lintegral_const,Measure.restrict_apply_univ,actualStep_type_event θ lowTypes measurableSet_lowTypes]
        exact mul_comm _ _
      _ ≤ _ := by
        apply lintegral_mono
        intro s
        by_cases hs : stepType s∈lowTypes
        · simp only [indicator_of_mem (show s∈{s | stepType s∈lowTypes} from hs)]
          exact hHi (stepType s)
        · simp only [indicator_of_notMem (show s∉{s | stepType s∈lowTypes} from hs),le_refl]
  let r : ℝ := (α*β).toReal
  have hab : 0<α*β := by positivity
  have hr : 0<r := ENNReal.toReal_pos hab.ne' (ENNReal.mul_ne_top hαtop hβtop)
  have hreal (θ : SpineType) : r≤(pairLaw θ).real goodPair :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hsucc θ)
  let θ₀ : SpineType := ⟨0,le_rfl,Real.pi_pos⟩
  have hp : pairLaw θ₀ goodPair≤1 := prob_le_one
  have hpR : (pairLaw θ₀).real goodPair≤1 := by
    simpa only [measureReal_def,ENNReal.toReal_one] using
      ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠⊤) hp
  have hr1 : r≤1 := (hreal θ₀).trans hpR
  refine ⟨1-r,sub_nonneg.mpr hr1,by linarith,?_⟩
  intro θ
  have hsum:=measureReal_add_measureReal_compl (μ:=pairLaw θ) measurableSet_goodPair
  rw [probReal_univ] at hsum
  have hbad : (pairLaw θ).real goodPairᶜ≤1-r := by linarith [hreal θ]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
    (ENNReal.ofReal_le_ofReal hbad)

end WP.V5.Brownian.SpineCut
