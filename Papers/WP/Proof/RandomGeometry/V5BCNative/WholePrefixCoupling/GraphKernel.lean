import Mathlib

/-! Mathlib disintegration of the literal deterministic (prefix, whole)
graph. These normal measure-kernel identities carry no desired BC law. -/
noncomputable section
namespace WP.V5.Brownian.BC.WholePrefixCoupling
open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter
open scoped ProbabilityTheory

variable {A X : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  [MeasurableSpace X] [MeasurableEq X]

def graphMeasure (μ : Measure A) (f : A → X) : Measure (X × A) := μ.map (fun a => (f a,a))

instance graphMeasure_probability (μ : Measure A) [IsProbabilityMeasure μ] (f : A → X) :
    IsProbabilityMeasure (graphMeasure μ f) := by unfold graphMeasure;infer_instance

def graphKernel (μ : Measure A) [IsProbabilityMeasure μ] (f : A → X) : Kernel X A :=
  (graphMeasure μ f).condKernel

instance graphKernel_markov (μ : Measure A) [IsProbabilityMeasure μ] (f : A → X) :
    IsMarkovKernel (graphKernel μ f) := by unfold graphKernel;infer_instance

instance graphKernel_isCond (μ : Measure A) [IsProbabilityMeasure μ] (f : A → X) :
    (graphMeasure μ f).IsCondKernel (graphKernel μ f) := by unfold graphKernel;infer_instance

omit [StandardBorelSpace A] [Nonempty A] [MeasurableEq X] in
lemma graphMeasure_fst (μ : Measure A) (f : A → X) (hf : Measurable f) :
    (graphMeasure μ f).fst=μ.map f := by
  have hm : Measurable (fun a : A => (f a,a)) := hf.prodMk measurable_id
  rw [Measure.fst,graphMeasure,Measure.map_map measurable_fst hm]
  rfl

omit [StandardBorelSpace A] [Nonempty A] [MeasurableEq X] in
lemma graphMeasure_snd (μ : Measure A) (f : A → X) (hf : Measurable f) :
    (graphMeasure μ f).snd=μ := by
  have hm : Measurable (fun a : A => (f a,a)) := hf.prodMk measurable_id
  rw [Measure.snd,graphMeasure,Measure.map_map measurable_snd hm]
  exact Measure.map_id

omit [MeasurableEq X] in
lemma graphKernel_comp (μ : Measure A) [IsProbabilityMeasure μ] (f : A → X) (hf : Measurable f) :
    graphKernel μ f ∘ₘ (μ.map f)=μ := by
  calc
    _=((graphMeasure μ f).fst ⊗ₘ graphKernel μ f).snd := by
      rw [Measure.snd_compProd,graphMeasure_fst μ f hf]
    _=(graphMeasure μ f).snd := congrArg Measure.snd ((graphMeasure μ f).disintegrate _)
    _=μ := graphMeasure_snd μ f hf

/-- The actual conditional measure is supported on the SAME prefix fibre;
this follows from Mathlib's proved disintegration, not a new hypothesis. -/
lemma graphKernel_fibre (μ : Measure A) [IsProbabilityMeasure μ] (f : A → X) (hf : Measurable f) :
    ∀ᵐ x ∂μ.map f,∀ᵐ a ∂graphKernel μ f x,f a=x := by
  have hg : ∀ᵐ q ∂graphMeasure μ f,f q.2=q.1 :=
    (ae_map_iff (hf.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)).mpr
      (Filter.Eventually.of_forall (fun _ => rfl))
  rw [←(graphMeasure μ f).disintegrate (graphKernel μ f)] at hg
  have h := Measure.ae_ae_of_ae_compProd hg
  rw [graphMeasure_fst μ f hf] at h
  exact h

omit [MeasurableEq X] in
lemma kernel_comap_comp_map {Y B : Type*} [MeasurableSpace Y] [MeasurableSpace B]
    (R : Measure Y) (κ : Kernel X B) (g : Y → X) (hg : Measurable g) :
    (κ.comap g hg) ∘ₘ R=κ ∘ₘ (R.map g) := by
  rw [←Kernel.comp_deterministic_eq_comap κ hg,←Measure.comp_assoc,
    Measure.deterministic_comp_eq_map hg]

end WP.V5.Brownian.BC.WholePrefixCoupling
