import Papers.WP.Proof.Geometry.PointedSamplingEmpirical

/-! Independent samples on the closed support with the distinguished root retained. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter ProbabilityTheory TopologicalSpace Function
open scoped Topology NNReal ENNReal ProbabilityTheory

namespace WP.V5.MeasuredGeometry.Sampling

abbrev Support (X : PolishPointedProbability) := ↥(rootedSupport X.toPointedMeasured)

def base (X : PolishPointedProbability) : Support X := ⟨X.root,Or.inr rfl⟩

instance (X : PolishPointedProbability) : CompleteSpace (Support X) :=
  (ProperGPSupport.rootedSupport_isClosed X.toPointedMeasured).completeSpace_coe

def supportLaw (X : PolishPointedProbability) : ProbabilityMeasure (Support X) :=
  ⟨X.measure.comap (Subtype.val : Support X → X), by
    constructor
    have hmap : (X.measure.comap (Subtype.val : Support X → X)).map Subtype.val = X.measure := by
      rw [map_comap_subtype_coe (ProperGPSupport.rootedSupport_isClosed _).measurableSet]
      apply Measure.restrict_eq_self_of_ae_mem
      exact (show ∀ᵐ x ∂X.measure, x ∈ X.measure.support from
        X.measure.support_mem_ae).mono fun _ hx => Or.inl hx
    simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      measure_univ] using congrArg (fun μ : Measure X => μ univ) hmap⟩

theorem supportLaw_map (X : PolishPointedProbability) :
    (supportLaw X).toMeasure.map Subtype.val = X.measure := by
  change (X.measure.comap (Subtype.val : Support X → X)).map Subtype.val = _
  rw [map_comap_subtype_coe (ProperGPSupport.rootedSupport_isClosed _).measurableSet]
  apply Measure.restrict_eq_self_of_ae_mem
  exact (show ∀ᵐ x ∂X.measure, x ∈ X.measure.support from
        X.measure.support_mem_ae).mono fun _ hx => Or.inl hx

def supportSequences (X : PolishPointedProbability) : Measure (ℕ → Support X) :=
  Measure.infinitePi fun _ : ℕ => (supportLaw X).toMeasure

instance (X : PolishPointedProbability) : IsProbabilityMeasure (supportSequences X) := by
  unfold supportSequences
  infer_instance

theorem supportSamples_indep (X : PolishPointedProbability) :
    iIndepFun (fun i (p : ℕ → Support X) => p i) (supportSequences X) :=
  iIndepFun_infinitePi (P:=fun _ : ℕ => (supportLaw X).toMeasure)
    (X:=fun _ t => t) (fun _ => measurable_id)

theorem empirical_iid {A : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology A] (μ : ProbabilityMeasure A) :
    ∀ᵐ p ∂Measure.infinitePi (fun _ : ℕ => μ.toMeasure), Tendsto (empirical p) atTop (𝓝 μ) := by
  let P := Measure.infinitePi (fun _ : ℕ => μ.toMeasure)
  let ξ (i : ℕ) (p : ℕ → A) := p i
  have hi : iIndepFun ξ P :=
    iIndepFun_infinitePi (P:=fun _ : ℕ => μ.toMeasure) (X:=fun _ t => t)
      (fun _ => measurable_id)
  exact empirical_tendsto_ae P μ ξ (fun _ _ h => hi.indepFun h)
    (fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => μ.toMeasure) i).hasLaw)

theorem supportSamples_good (X : PolishPointedProbability) :
    ∀ᵐ p ∂supportSequences X, Tendsto (empirical p) atTop (𝓝 (supportLaw X)) :=
  empirical_iid (supportLaw X)

theorem supportSamples_compact (X : PolishPointedProbability) :
    ∃ C : Set (ℕ → Support X), IsCompact C ∧ (2:ℝ≥0∞)⁻¹ < supportSequences X C ∧
      ∀ p ∈ C, Tendsto (empirical p) atTop (𝓝 (supportLaw X)) := by
  have hae := supportSamples_good X
  obtain ⟨T,hT,hTm,hT0⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  have hlarge : (2:ℝ≥0∞)⁻¹ < supportSequences X Tᶜ := by
    rw [(prob_compl_eq_zero_iff hTm.compl).mp (by simpa using hT0)]
    exact ENNReal.one_half_lt_one
  obtain ⟨C,hCT,hC,hc⟩ := hTm.compl.exists_lt_isCompact hlarge
  exact ⟨C,hC,hc,fun p hp => Classical.byContradiction fun h => hCT hp (hT h)⟩

def samplePrefix (X : PolishPointedProbability) (k : ℕ) (p : ℕ → Support X) :
    Fin k → X := fun i => (p i.val).val

theorem samplePrefix_continuous (X : PolishPointedProbability) (k : ℕ) :
    Continuous (samplePrefix X k) := by
  unfold samplePrefix
  fun_prop

theorem samplePrefix_law (X : PolishPointedProbability) (k : ℕ) :
    (supportSequences X).map (samplePrefix X k) = Measure.pi (fun _ : Fin k => X.measure) := by
  let f := fun (i : Fin k) (p : ℕ → Support X) => (p i.val).val
  have hi : iIndepFun f (supportSequences X) :=
    ((supportSamples_indep X).precomp (Fin.val_injective (n:=k))).comp
      (fun _ => Subtype.val) (fun _ => measurable_subtype_coe)
  have hm (i : Fin k) : Measurable (f i) :=
    measurable_subtype_coe.comp (measurable_pi_apply _)
  have he (i : Fin k) : (supportSequences X).map (f i) = X.measure := by
    change (supportSequences X).map (Subtype.val ∘ fun p => p i.val) = _
    rw [← Measure.map_map measurable_subtype_coe (measurable_pi_apply _),
      supportSequences, Measure.infinitePi_map_eval, supportLaw_map]
  change (supportSequences X).map (fun p i => f i p) = _
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mp hi]
  simp only [he]

end WP.V5.MeasuredGeometry.Sampling
