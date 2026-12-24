import Papers.WP.Proof.RandomGeometry.V5BCNative.WholePrefixCoupling.GraphKernel

/-! Genuine whole-space lifting of a given pushforward coupling, using
Mathlib's proved conditional kernels. Exact marginals and the WHOLE prefix
pair pushforward are established; no lifting conclusion is a field. -/
noncomputable section
namespace WP.V5.Brownian.BC.WholePrefixCoupling
open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter
open scoped ProbabilityTheory

variable {A B X Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [MeasurableSpace X] [MeasurableEq X] [MeasurableSpace Y] [MeasurableEq Y]

def pairedKernel (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν]
    (f : A → X) (g : B → Y) : Kernel (X × Y) (A × B) :=
  ((graphKernel μ f).comap Prod.fst measurable_fst) ×ₖ
    ((graphKernel ν g).comap Prod.snd measurable_snd)

instance pairedKernel_markov (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν]
    (f : A → X) (g : B → Y) : IsMarkovKernel (pairedKernel μ ν f g) := by
  unfold pairedKernel
  infer_instance

def liftedMeasure (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν]
    (f : A → X) (g : B → Y) (R : Measure (X × Y)) : Measure (A × B) :=
  pairedKernel μ ν f g ∘ₘ R

instance liftedMeasure_probability (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : Measure B) [IsProbabilityMeasure ν] (f : A → X) (g : B → Y)
    (R : Measure (X × Y)) [IsProbabilityMeasure R] :
    IsProbabilityMeasure (liftedMeasure μ ν f g R) := by unfold liftedMeasure;infer_instance

omit [MeasurableEq X] [MeasurableEq Y] in
lemma liftedMeasure_fst (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν]
    (f : A → X) (hf : Measurable f) (g : B → Y) (R : Measure (X × Y))
    (hR : R.map Prod.fst=μ.map f) : (liftedMeasure μ ν f g R).map Prod.fst=μ := by
  rw [liftedMeasure,Measure.map_comp _ _ measurable_fst,←Kernel.fst_eq,
    pairedKernel,Kernel.fst_prod,kernel_comap_comp_map, hR,graphKernel_comp μ f hf]

omit [MeasurableEq X] [MeasurableEq Y] in
lemma liftedMeasure_snd (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν]
    (f : A → X) (g : B → Y) (hg : Measurable g) (R : Measure (X × Y))
    (hR : R.map Prod.snd=ν.map g) : (liftedMeasure μ ν f g R).map Prod.snd=ν := by
  rw [liftedMeasure,Measure.map_comp _ _ measurable_snd,←Kernel.snd_eq,
    pairedKernel,Kernel.snd_prod,kernel_comap_comp_map, hR,graphKernel_comp ν g hg]

lemma liftedMeasure_pair_map (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : Measure B) [IsProbabilityMeasure ν] (f : A → X) (hf : Measurable f)
    (g : B → Y) (hg : Measurable g) (R : Measure (X × Y)) [IsProbabilityMeasure R]
    (hRfst : R.map Prod.fst=μ.map f) (hRsnd : R.map Prod.snd=ν.map g) :
    (liftedMeasure μ ν f g R).map (fun q => (f q.1,g q.2))=R := by
  have ha : ∀ᵐ q ∂ R,∀ᵐ a ∂ graphKernel μ f q.1,f a=q.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [hRfst];exact graphKernel_fibre μ f hf)
  have hb : ∀ᵐ q ∂ R,∀ᵐ b ∂ graphKernel ν g q.2,g b=q.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (by rw [hRsnd];exact graphKernel_fibre ν g hg)
  have hpair : ∀ᵐ q ∂ R,∀ᵐ t ∂ pairedKernel μ ν f g q,(f t.1,g t.2)=q := by
    filter_upwards [ha,hb] with q hqa hqb
    rw [pairedKernel,Kernel.prod_apply]
    change ∀ᵐ t ∂(graphKernel μ f q.1).prod (graphKernel ν g q.2),(f t.1,g t.2)=q
    have hms : MeasurableSet {t : A × B | (f t.1,g t.2)=q} := by
      have hh := (measurableSet_eq_fun (hf.comp (measurable_fst : Measurable (Prod.fst : A × B → A)))
        (measurable_const : Measurable (fun _ : A × B => q.1))).inter
        (measurableSet_eq_fun (hg.comp measurable_snd) (measurable_const : Measurable (fun _ : A × B => q.2)))
      simpa only [Prod.ext_iff,Set.ofPred_and,Function.comp_def] using hh
    apply (Measure.ae_prod_iff_ae_ae hms).mpr
    filter_upwards [hqa] with a ha
    filter_upwards [hqb] with b hb
    exact Prod.ext ha hb
  let J : Measure ((X × Y) × (A × B)) := R ⊗ₘ pairedKernel μ ν f g
  have hms : MeasurableSet {t : (X × Y) × (A × B) | (f t.2.1,g t.2.2)=t.1} := by
    have hh := (measurableSet_eq_fun (hf.comp (measurable_snd.fst : Measurable (fun t : (X × Y) × (A × B) => t.2.1)))
      measurable_fst.fst).inter (measurableSet_eq_fun (hg.comp measurable_snd.snd) measurable_fst.snd)
    simpa only [Prod.ext_iff,Set.ofPred_and,Function.comp_def] using hh
  have hae : ∀ᵐ t ∂ J,(f t.2.1,g t.2.2)=t.1 := Measure.ae_compProd_of_ae_ae hms hpair
  have hfg : Measurable (fun q : A × B => (f q.1,g q.2)) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  calc
    _=J.map (fun t => (f t.2.1,g t.2.2)) := by
      rw [liftedMeasure,←Measure.snd_compProd R (pairedKernel μ ν f g),Measure.snd,
        Measure.map_map hfg measurable_snd]
      rfl
    _=J.map Prod.fst := Measure.map_congr hae
    _=R := by change J.fst=R;exact Measure.fst_compProd R (pairedKernel μ ν f g)

/-- True lifting, with exact whole marginals and exact joint pushforward.
The generic hypotheses are only ordinary probability/measurable-space
conditions; the actual BC use will discharge each on its literal carriers. -/
theorem exists_whole_lift (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : Measure B) [IsProbabilityMeasure ν] (f : A → X) (hf : Measurable f)
    (g : B → Y) (hg : Measurable g) (R : Measure (X × Y)) [IsProbabilityMeasure R]
    (hRfst : R.map Prod.fst=μ.map f) (hRsnd : R.map Prod.snd=ν.map g) :
    ∃ Q : Measure (A × B),IsProbabilityMeasure Q ∧ Q.map Prod.fst=μ ∧ Q.map Prod.snd=ν ∧
      Q.map (fun q => (f q.1,g q.2))=R :=
  ⟨liftedMeasure μ ν f g R,inferInstance,liftedMeasure_fst μ ν f hf g R hRfst,
    liftedMeasure_snd μ ν f g hg R hRsnd,liftedMeasure_pair_map μ ν f hf g hg R hRfst hRsnd⟩

end WP.V5.Brownian.BC.WholePrefixCoupling
