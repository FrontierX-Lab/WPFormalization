import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalDictionary.SplitTransition
import Mathlib.Probability.Kernel.Composition.Prod

/-! A measurable realization of the already defined actual finite prefixes.
The auxiliary angle retraction is used only off the actual step support. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.TerminalDictionary
open MeasureTheory ProbabilityTheory Set
open WP.V5.Brownian.BC BC.Common BC.Common.Followup SpineKernel
open StationaryAnalytic

def validAngle (x:ℝ) : SpineType :=
  if h:x∈Ico 0 Real.pi then ⟨x,h⟩ else ⟨0,by simp [Real.pi_pos]⟩

lemma validAngle_of_valid (x:ℝ) (hx:x∈Ico 0 Real.pi) : validAngle x=⟨x,hx⟩ := by
  simp only [validAngle,dite_eq_left hx]

lemma measurable_validAngle : Measurable validAngle := by
  have hm : Measurable (fun x:ℝ=>if x∈Ico 0 Real.pi then x else 0) :=
    Measurable.ite measurableSet_Ico measurable_id measurable_const
  have hh (x:ℝ) : (if x∈Ico 0 Real.pi then x else 0)∈Ico 0 Real.pi := by
    split_ifs with hx
    · exact hx
    · exact ⟨le_rfl,Real.pi_pos⟩
  convert hm.subtype_mk (h:=hh) using 1
  funext x
  apply Subtype.ext
  dsimp only [validAngle]
  split_ifs <;> rfl

lemma step_continuation_ae_valid (θ:SpineType) :
    ∀ᵐ s ∂spineStepMeasure θ.val,continuationType s∈Ico 0 Real.pi := by
  have ht : ∀ᵐ b ∂spineTransitionMeasure θ,b∈Ico 0 Real.pi :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)
  rw [←step_transition_map] at ht
  exact ae_of_ae_map (measurable_snd.fst.snd.aemeasurable) ht

def actualStepKernel : Kernel SpineType SpineStep where
  toFun θ:=spineStepMeasure θ.val
  measurable':=BC.Common.Followup.ordinary_kernel_measurability.2.comp measurable_subtype_coe

lemma actualStepKernel_apply (θ:SpineType) : actualStepKernel θ=spineStepMeasure θ.val := rfl

instance actualStepKernel_markov : IsMarkovKernel actualStepKernel where
  isProbabilityMeasure θ:=by
    let :=spine_density_probabilities_proved.2 θ
    have h : IsProbabilityMeasure ((spineStepMeasure θ.val).map continuationType) := by
      rw [step_transition_map]
      infer_instance
    let :=h
    exact Measure.isProbabilityMeasure_of_map (μ:=spineStepMeasure θ.val)
      (f:=continuationType) measurable_snd.fst.snd.aemeasurable

lemma measurable_cons (h:ℕ) :
    Measurable (fun q:SpineStep×PrefixData h=>(Fin.cons q.1 q.2 : PrefixData (h+1))) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

def appendPrefixKernel (h:ℕ) (K:Kernel SpineType (PrefixData h)) :
    Kernel SpineStep (PrefixData (h+1)) :=
  ((Kernel.id : Kernel SpineStep SpineStep) ×ₖ
    K.comap (fun s=>validAngle (continuationType s))
      (measurable_validAngle.comp measurable_snd.fst.snd)).map
    (fun q=>Fin.cons q.1 q.2)

instance appendPrefixKernel_markov (h:ℕ) (K:Kernel SpineType (PrefixData h))
    [IsMarkovKernel K] : IsMarkovKernel (appendPrefixKernel h K) := by
  unfold appendPrefixKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_cons h)

lemma appendPrefixKernel_apply (h:ℕ) (K:Kernel SpineType (PrefixData h))
    [IsMarkovKernel K] (s:SpineStep) :
    appendPrefixKernel h K s=(K (validAngle (continuationType s))).map (Fin.cons s) := by
  rw [appendPrefixKernel,Kernel.map_apply _ (measurable_cons h),Kernel.prod_apply,
    Kernel.id_apply,Kernel.comap_apply,Measure.dirac_prod,
    Measure.map_map (measurable_cons h) measurable_prodMk_left]
  rfl

def orderedPrefixKernel (h:ℕ) : Kernel SpineType (PrefixData h) :=
  Nat.rec (motive:=fun h=>Kernel SpineType (PrefixData h))
    (Kernel.deterministic (fun _=>fun i=>Fin.elim0 i) measurable_const)
    (fun h K=>appendPrefixKernel h K ∘ₖ actualStepKernel) h

lemma orderedPrefixKernel_zero : orderedPrefixKernel 0=
    Kernel.deterministic (fun _=>fun i=>Fin.elim0 i) measurable_const := rfl

lemma orderedPrefixKernel_succ (h:ℕ) : orderedPrefixKernel (h+1)=
    appendPrefixKernel h (orderedPrefixKernel h) ∘ₖ actualStepKernel := rfl

instance orderedPrefixKernel_markov (h:ℕ) : IsMarkovKernel (orderedPrefixKernel h) := by
  induction h with
  | zero => rw [orderedPrefixKernel_zero];infer_instance
  | succ h ih =>
    let :=ih
    rw [orderedPrefixKernel_succ]
    infer_instance

lemma orderedPrefixKernel_eq_actual (h:ℕ) (θ:SpineType) :
    orderedPrefixKernel h θ=prefixMeasure h θ.val := by
  induction h generalizing θ with
  | zero => rw [orderedPrefixKernel_zero,Kernel.deterministic_apply];rfl
  | succ h ih =>
    rw [orderedPrefixKernel_succ,Kernel.comp_apply,actualStepKernel_apply,prefixMeasure]
    apply Measure.bind_congr_right
    filter_upwards [step_continuation_ae_valid θ] with s hs
    rw [appendPrefixKernel_apply,validAngle_of_valid _ hs,ih]

lemma measurable_prefix_terminal (h:ℕ) :
    Measurable (fun q:ℝ×PrefixData h=>prefixTerminal q.1 h q.2) := by
  induction h with
  | zero => exact measurable_fst
  | succ h ih =>
    have h0:Measurable (fun q:ℝ×PrefixData (h+1)=>q.2 0):=
      (measurable_pi_apply (0:Fin (h+1))).comp measurable_snd
    have ht:Measurable (fun q:ℝ×PrefixData (h+1)=>fun i:Fin h=>q.2 i.succ):=
      measurable_pi_iff.mpr fun i=>(measurable_pi_apply i.succ).comp measurable_snd
    exact ih.comp (h0.snd.fst.snd.prodMk ht)

end WP.V5.Brownian.TerminalDictionary
