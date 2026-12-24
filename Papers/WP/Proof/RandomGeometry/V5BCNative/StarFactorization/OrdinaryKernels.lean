import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.MeasureKernels

/-! Actual finite-forest and selected-port kernels on the native complete
root decoration. All continuous root coordinates are retained measurably. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StarFactor
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot

theorem measurable_attachOrdinaryChildren : Measurable attachOrdinaryChildren := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hmk : Measurable (fun q : (Coordinates p.shape × PatchRootMark p) × FiniteChildren p =>
      (⟨p,q⟩ : FiniteForestSeed)) := WP.V5.BC.measurable_sigma_inclusion p
  have hm := measurable_measure_prodMk_left
    (ν := Measure.pi (fun _ : BlackPort p => ordinaryChildLaw)) (hA.preimage hmk)
  convert hm using 1
  funext d
  change ((Measure.pi (fun _ : BlackPort p => ordinaryChildLaw)).map
    (fun c => (⟨p,(d,c)⟩ : FiniteForestSeed))) A = _
  have hf : Measurable (fun c : FiniteChildren p => (⟨p,(d,c)⟩ : FiniteForestSeed)) :=
    hmk.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hf hA]
  rfl

def ordinaryForestKernel : Kernel RootDecoration FiniteForestSeed where
  toFun := attachOrdinaryChildren
  measurable' := measurable_attachOrdinaryChildren

/-- The only probability premise is the ordinary independently classical
pi/2 Boltzmann law, a FIXED actual measure, not an arbitrary probability model. -/
instance ordinaryForestKernel_markov [IsProbabilityMeasure ordinaryChildLaw] :
    IsMarkovKernel ordinaryForestKernel := by
  constructor
  intro d
  change IsProbabilityMeasure ((Measure.pi (fun _ : BlackPort d.1 => ordinaryChildLaw)).map _)
  infer_instance

instance finiteForestLaw_sfinite [IsProbabilityMeasure ordinaryChildLaw] : SFinite finiteForestLaw := by
  change SFinite (ordinaryForestKernel ∘ₘ rootDecorationQ)
  infer_instance

def completeAtPort (d : RootDecoration) (I : BlackPort d.1) : Measure CompleteDecoration :=
  (Measure.pi (fun _ : OtherPort d.1 I => ordinaryChildLaw)).map
    (fun others => ⟨d.1,(d.2,⟨I,others⟩)⟩)

theorem attachCompleteDecoration_sum (d : RootDecoration) :
    attachCompleteDecoration d = (blackPorts d.1 : ℝ≥0∞)⁻¹ •
      Measure.sum (fun I : BlackPort d.1 => completeAtPort d I) := by
  rw [attachCompleteDecoration, uniformBlackPort,
    Measure.bind_smul _ _ (measurable_of_countable _).aemeasurable]
  congr 1
  ext A hA
  rw [Measure.bind_apply hA (measurable_of_countable _).aemeasurable,
    lintegral_count, Measure.sum_apply _ hA]
  rfl

theorem measurable_completeAtPort (p : PatchShape) (I : BlackPort p) :
    Measurable (fun d : Coordinates p.shape × PatchRootMark p =>
      completeAtPort ⟨p,d⟩ I) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hI : Measurable (fun f : OtherChildren p I => (⟨I,f⟩ : Σ J : BlackPort p, OtherChildren p J)) :=
    WP.V5.BC.measurable_sigma_inclusion I
  have hmk : Measurable (fun q : (Coordinates p.shape × PatchRootMark p) × OtherChildren p I =>
      (⟨p,(q.1,⟨I,q.2⟩)⟩ : CompleteDecoration)) :=
    (WP.V5.BC.measurable_sigma_inclusion p).comp
      (measurable_fst.prodMk (hI.comp measurable_snd))
  have hm := measurable_measure_prodMk_left
    (ν := Measure.pi (fun _ : OtherPort p I => ordinaryChildLaw)) (hA.preimage hmk)
  convert hm using 1
  funext d
  change ((Measure.pi (fun _ : OtherPort p I => ordinaryChildLaw)).map
    (fun f => (⟨p,(d,⟨I,f⟩)⟩ : CompleteDecoration))) A = _
  have hf : Measurable (fun f : OtherChildren p I => (⟨p,(d,⟨I,f⟩)⟩ : CompleteDecoration)) :=
    hmk.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hf hA]
  rfl

theorem measurable_attachCompleteDecoration : Measurable attachCompleteDecoration := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  apply Measure.measurable_of_measurable_coe
  intro A hA
  change Measurable (fun d : Coordinates p.shape × PatchRootMark p => attachCompleteDecoration ⟨p,d⟩ A)
  simp_rw [attachCompleteDecoration_sum, Measure.smul_apply, Measure.sum_apply _ hA, smul_eq_mul]
  apply Measurable.const_mul
  apply Measurable.tsum
  intro I
  exact (Measure.measurable_coe hA).comp (measurable_completeAtPort p I)

def completeDecorationKernel : Kernel RootDecoration CompleteDecoration where
  toFun := attachCompleteDecoration
  measurable' := measurable_attachCompleteDecoration

theorem completeAtPort_probability [IsProbabilityMeasure ordinaryChildLaw]
    (d : RootDecoration) (I : BlackPort d.1) : IsProbabilityMeasure (completeAtPort d I) := by
  unfold completeAtPort
  infer_instance

instance completeDecorationKernel_markov [IsProbabilityMeasure ordinaryChildLaw] :
    IsMarkovKernel completeDecorationKernel := by
  constructor
  intro d
  letI := uniformBlackPort_probability d.1
  constructor
  rw [show completeDecorationKernel d = (uniformBlackPort d.1).bind (completeAtPort d) by rfl,
    Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
  have he : (fun I : BlackPort d.1 => completeAtPort d I univ) = fun _ => (1 : ℝ≥0∞) := by
    funext I
    letI := completeAtPort_probability d I
    exact measure_univ
  rw [he, lintegral_one, measure_univ]

instance infiniteCompleteDecorationLaw_sfinite [IsProbabilityMeasure ordinaryChildLaw] :
    SFinite infiniteCompleteDecorationLaw := by
  change SFinite (completeDecorationKernel ∘ₘ sizeBiasedRootQ)
  infer_instance

end WP.V5.Brownian.BC.StarFactor
