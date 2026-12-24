import Mathlib.MeasureTheory.Measure.Prokhorov
import Papers.WP.Proof.Local.FiniteFactorial.BindIntegral

/-! The deterministic conformal limit theorem feeds the area-biased
random laws in Appendix N.2 through their barycenters. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology

namespace WP.V5.Local.ConformalWitness.DenseEndpoint

section ProbabilityBarycenter

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [HasOuterApproxClosed X] [MeasurableSpace (ProbabilityMeasure X)]
  [OpensMeasurableSpace (ProbabilityMeasure X)]

/-- Evaluating a varying weak probability law on any Borel event is
measurable. Open sets use Portmanteau and Borel sets use the π-system. -/
theorem probability_law_toMeasure_measurable :
    Measurable (fun ν : ProbabilityMeasure X => (ν : Measure X)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  refine MeasurableSpace.induction_on_inter
    (C := fun U _ => Measurable (fun ν : ProbabilityMeasure X => (ν : Measure X) U))
    (s := {U | IsOpen U}) BorelSpace.measurable_eq ?_ ?_ ?_ ?_ ?_ s hs
  · intro U hU V hV _
    exact hU.inter hV
  · simp
  · intro U hU
    have hLower : LowerSemicontinuous (fun ν : ProbabilityMeasure X => (ν : Measure X) U) := by
      apply lowerSemicontinuous_iff_le_liminf.mpr
      intro ν
      exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
        (μ := ν) (μs := id) tendsto_id hU
    exact hLower.measurable
  · intro U hU hEval
    have hCompl (ν : ProbabilityMeasure X) :
        (ν : Measure X) Uᶜ = 1 - (ν : Measure X) U := by
      rw [measure_compl hU (measure_ne_top _ _), measure_univ]
    rw [show (fun ν : ProbabilityMeasure X => (ν : Measure X) Uᶜ) =
        (fun _ : ProbabilityMeasure X => (1 : ℝ≥0∞)) - (fun ν : ProbabilityMeasure X => (ν : Measure X) U) from
      funext hCompl]
    exact measurable_const.sub hEval
  · intro U hD hU hEval
    simp_rw [measure_iUnion hD hU]
    exact Measurable.tsum hEval

/-- Barycenter of the actual probability distribution of probabilities. -/
def probabilityLawBarycenter (η : ProbabilityMeasure (ProbabilityMeasure X)) : ProbabilityMeasure X :=
  ⟨(η : Measure (ProbabilityMeasure X)).bind (fun ν => (ν : Measure X)),⟨by
    rw [Measure.bind_apply MeasurableSet.univ
      probability_law_toMeasure_measurable.aemeasurable]
    simp⟩⟩

/-- The barycenter preserves the exact weak limit of area-biased
random probability laws. -/
theorem continuous_probabilityLawBarycenter :
    Continuous (probabilityLawBarycenter : ProbabilityMeasure (ProbabilityMeasure X) →
      ProbabilityMeasure X) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  let g : BoundedContinuousFunction (ProbabilityMeasure X) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun ν : ProbabilityMeasure X => ∫ y, f y ∂(ν : Measure X))
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f) ‖f‖ (by
        intro ν
        simpa using (norm_integral_le_of_norm_le_const
          (μ := (ν : Measure X)) (Filter.Eventually.of_forall f.norm_coe_le_norm)))
  have hEq (η : ProbabilityMeasure (ProbabilityMeasure X)) :
      (∫ y, f y ∂(probabilityLawBarycenter η : Measure X)) =
        ∫ ν, g ν ∂(η : Measure (ProbabilityMeasure X)) := by
    change (∫ y, f y ∂(η : Measure (ProbabilityMeasure X)).bind
      (fun ν => (ν : Measure X))) = _
    have hInt : Integrable f (probabilityLawBarycenter η : Measure X) :=
      f.integrable (probabilityLawBarycenter η : Measure X)
    exact WP.V5.Local.Factorial.InversionProof.integral_bind
      (η : Measure (ProbabilityMeasure X)) (fun ν => (ν : Measure X))
      probability_law_toMeasure_measurable f hInt
  simpa only [hEq] using ProbabilityMeasure.continuous_integral_boundedContinuousFunction g

/-- If almost every law is concentrated on a Borel event, then so is
the exact barycenter. -/
theorem probabilityLawBarycenter_null_of_ae
    (η : ProbabilityMeasure (ProbabilityMeasure X)) {A : Set X} (hA : MeasurableSet A)
    (hNull : ∀ᵐ (ν : ProbabilityMeasure X) ∂(η : Measure (ProbabilityMeasure X)), (ν : Measure X) A = 0) :
    (probabilityLawBarycenter η : Measure X) A = 0 := by
  change ((η : Measure (ProbabilityMeasure X)).bind (fun ν => (ν : Measure X))) A = _
  rw [Measure.bind_apply hA probability_law_toMeasure_measurable.aemeasurable]
  rw [lintegral_congr_ae hNull, lintegral_zero]

/-- Barycenter nullity only needs a measurable representative for the
event under that barycenter. The common error set is a Borel null
set for almost every constituent law. -/
theorem probabilityLawBarycenter_null_of_ae_nullMeasurable
    (η : ProbabilityMeasure (ProbabilityMeasure X)) {A : Set X}
    (hA : NullMeasurableSet A (probabilityLawBarycenter η : Measure X))
    (hNull : ∀ᵐ (ν : ProbabilityMeasure X) ∂(η : Measure (ProbabilityMeasure X)),
      (ν : Measure X) A = 0) :
    (probabilityLawBarycenter η : Measure X) A = 0 := by
  let μ : Measure X := probabilityLawBarycenter η
  obtain ⟨U,hU,hEq⟩ := hA
  let V : Set X := {x | x ∈ U ∧ x ∉ A}
  let T := toMeasurable μ V
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hAvoid : ∀ᵐ x ∂μ, x ∉ V := by
    filter_upwards [hEq] with x hx hxV
    exact hxV.2 (hx.mpr hxV.1)
  have hV : μ V = 0 := by simpa only [not_not, Set.ofPred_mem_eq] using (ae_iff.mp hAvoid)
  have hT₀ : μ T = 0 := (measure_toMeasurable (μ := μ) V).trans hV
  have hConstituent : ∀ᵐ ν : ProbabilityMeasure X ∂(η : Measure (ProbabilityMeasure X)),
      (ν : Measure X) T = 0 := by
    change ((η : Measure (ProbabilityMeasure X)).bind
      (fun ν => (ν : Measure X))) T = 0 at hT₀
    rw [Measure.bind_apply hT probability_law_toMeasure_measurable.aemeasurable] at hT₀
    exact (lintegral_eq_zero_iff ((Measure.measurable_coe hT).comp
      probability_law_toMeasure_measurable)).mp hT₀
  have hSub : U ⊆ A ∪ T := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · exact Or.inr (subset_toMeasurable μ V ⟨hx,hxA⟩)
  have hUNull : μ U = 0 := by
    apply probabilityLawBarycenter_null_of_ae η hU
    filter_upwards [hConstituent,hNull] with ν hν hνA
    apply le_antisymm
    · calc
        (ν : Measure X) U ≤ (ν : Measure X) A + (ν : Measure X) T :=
          (measure_mono hSub).trans (measure_union_le _ _)
        _ = 0 := by rw [hν,hνA,zero_add]
    · exact bot_le
  exact (measure_congr hEq).trans hUNull

/-- A barycenter of the distribution of rooted laws is the mixture over
the original probability space. -/
theorem probabilityLawBarycenter_map_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (ξ : ProbabilityMeasure Ω) {q : Ω → ProbabilityMeasure X} (hq : AEMeasurable q (ξ : Measure Ω)) :
    (probabilityLawBarycenter (ξ.map q) : Measure X) =
      (ξ : Measure Ω).bind (fun z => (q z : Measure X)) := by
  ext A hA
  change ((ξ.map q : ProbabilityMeasure (ProbabilityMeasure X)) : Measure _).bind
    (fun ν : ProbabilityMeasure X => (ν : Measure X)) A = _
  have hEval : Measurable (fun ν : ProbabilityMeasure X => (ν : Measure X) A) :=
    (Measure.measurable_coe hA).comp probability_law_toMeasure_measurable
  have hQm : AEMeasurable (fun z => (q z : Measure X)) (ξ : Measure Ω) :=
    probability_law_toMeasure_measurable.comp_aemeasurable hq
  rw [Measure.bind_apply hA probability_law_toMeasure_measurable.aemeasurable,
    ProbabilityMeasure.toMeasure_map, lintegral_map' hEval.aemeasurable hq,
    Measure.bind_apply hA hQm]

theorem probabilityLawBarycenter_map {Ω : Type*} [MeasurableSpace Ω]
    (ξ : ProbabilityMeasure Ω) {q : Ω → ProbabilityMeasure X} (hq : Measurable q) :
    (probabilityLawBarycenter (ξ.map q) : Measure X) =
      (ξ : Measure Ω).bind (fun z => (q z : Measure X)) :=
  probabilityLawBarycenter_map_of_aemeasurable ξ hq.aemeasurable

end ProbabilityBarycenter

section DeterministicLimits

variable {Y : Type*} [TopologicalSpace Y]

private def realizedLawTail (K : ℕ → Set Y) (m : ℕ) : Set Y := ⋃ n ∈ Ici m, K n

private theorem exists_realized_laws_converging_to_tail_limit [FirstCountableTopology Y]
    (K : ℕ → Set Y) (q : Y) (hq : ∀ m, q ∈ closure (realizedLawTail K m)) :
    ∃ (n : ℕ → ℕ) (u : ℕ → Y), Tendsto n atTop atTop ∧
      (∀ m, u m ∈ K (n m)) ∧ Tendsto u atTop (𝓝 q) := by
  obtain ⟨U,hU⟩ := (𝓝 q).exists_antitone_basis
  have h (m : ℕ) : ∃ n ≥ m, ∃ u ∈ K n, u ∈ U m := by
    obtain ⟨u,hu,hTail⟩ := mem_closure_iff_nhds.mp (hq m) (U m) (hU.toHasBasis.mem_of_mem trivial)
    obtain ⟨n,hn,hK⟩ := mem_iUnion₂.mp hTail
    exact ⟨n,hn,u,hK,hu⟩
  choose n hn u hu hIn using h
  refine ⟨n,u,tendsto_atTop_mono hn tendsto_id,hu,hU.toHasBasis.tendsto_right_iff.mpr ?_⟩
  intro m _
  exact (eventually_ge_atTop m).mono fun r hr => hU.antitone hr (hIn r)

/-- Any weak limit of random realized laws is carried by the sequential
limits of actual deterministic realizations at arbitrarily large sizes. -/
theorem ae_limit_law_deterministic_sequence_of_closed_support [FirstCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
    (K : ℕ → Set Y) (ηs : ℕ → ProbabilityMeasure Y) (η : ProbabilityMeasure Y)
    (hη : Tendsto ηs atTop (𝓝 η))
    (hK : ∀ n Z, IsClosed Z → K n ⊆ Z → (ηs n : Measure Y) Zᶜ = 0) :
    ∀ᵐ ν ∂(η : Measure Y), ∃ (n : ℕ → ℕ) (u : ℕ → Y),
      Tendsto n atTop atTop ∧ (∀ m, u m ∈ K (n m)) ∧ Tendsto u atTop (𝓝 ν) := by
  have hClosed (m : ℕ) : ∀ᵐ ν ∂(η : Measure Y), ν ∈ closure (realizedLawTail K m) := by
    let U := (closure (realizedLawTail K m))ᶜ
    have hU : IsOpen U := isClosed_closure.isOpen_compl
    have hZero : ∀ᶠ n in atTop, (ηs n : Measure Y) U = 0 := by
      filter_upwards [eventually_ge_atTop m] with n hn
      exact hK n _ isClosed_closure fun ν hν =>
        subset_closure (mem_iUnion₂.mpr ⟨n,hn,hν⟩)
    have hBound := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hη hU
    have hLim : liminf (fun n => (ηs n : Measure Y) U) atTop = 0 :=
      (liminf_congr hZero).trans (liminf_const 0)
    exact ae_iff.mpr (le_antisymm (hBound.trans_eq hLim) bot_le)
  filter_upwards [ae_all_iff.mpr hClosed] with ν hν
  exact exists_realized_laws_converging_to_tail_limit K ν hν

/-- The deterministic realization conclusion when each law is already
carried almost everywhere by the corresponding range. -/
theorem ae_limit_law_deterministic_sequence [FirstCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
    (K : ℕ → Set Y) (ηs : ℕ → ProbabilityMeasure Y) (η : ProbabilityMeasure Y)
    (hη : Tendsto ηs atTop (𝓝 η)) (hK : ∀ n, ∀ᵐ ν ∂(ηs n : Measure Y), ν ∈ K n) :
    ∀ᵐ ν ∂(η : Measure Y), ∃ (n : ℕ → ℕ) (u : ℕ → Y),
      Tendsto n atTop atTop ∧ (∀ m, u m ∈ K (n m)) ∧ Tendsto u atTop (𝓝 ν) :=
  ae_limit_law_deterministic_sequence_of_closed_support K ηs η hη
    (fun n _ _ hZ => ae_iff.mp ((hK n).mono fun _ hν => hZ hν))

end DeterministicLimits

/-- The area-biased mixture step of N.2. Any event of measure one
for all deterministic distributional limits has measure one under
the barycenter of a weak limiting distribution of those laws. -/
theorem dense_endpoint_barycenter_null_of_deterministic_limits
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] [MeasurableSpace (ProbabilityMeasure X)]
    [OpensMeasurableSpace (ProbabilityMeasure X)] [HasOuterApproxClosed (ProbabilityMeasure X)]
    [FirstCountableTopology (ProbabilityMeasure X)]
    (K : ℕ → Set (ProbabilityMeasure X))
    (ηs : ℕ → ProbabilityMeasure (ProbabilityMeasure X)) (η : ProbabilityMeasure (ProbabilityMeasure X))
    (hη : Tendsto ηs atTop (𝓝 η)) (hK : ∀ n, ∀ᵐ ν ∂(ηs n : Measure (ProbabilityMeasure X)), ν ∈ K n)
    {A : Set X} (hA : MeasurableSet A)
    (hDet : ∀ (n : ℕ → ℕ) (u : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X),
      Tendsto n atTop atTop → (∀ m, u m ∈ K (n m)) → Tendsto u atTop (𝓝 ν) →
      (ν : Measure X) A = 0) :
    (probabilityLawBarycenter η : Measure X) A = 0 := by
  apply probabilityLawBarycenter_null_of_ae η hA
  filter_upwards [ae_limit_law_deterministic_sequence K ηs η hη hK] with ν hν
  obtain ⟨n,u,hn,hu,hq⟩ := hν
  exact hDet n u ν hn hu hq

/-- Compactness of the possible rooted laws gives a subsequence of
barycenters and transfers the deterministic null event to its limit. -/
theorem exists_dense_endpoint_mixture_limit_null_of_closed_support
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] [MeasurableSpace (ProbabilityMeasure X)]
    [BorelSpace (ProbabilityMeasure X)] [HasOuterApproxClosed (ProbabilityMeasure X)]
    [FirstCountableTopology (ProbabilityMeasure X)] [T2Space (ProbabilityMeasure X)]
    [FirstCountableTopology (ProbabilityMeasure (ProbabilityMeasure X))]
    (K : ℕ → Set (ProbabilityMeasure X)) {C : Set (ProbabilityMeasure X)}
    (hC : IsCompact C) (hKC : ∀ n, K n ⊆ C)
    (ηs : ℕ → ProbabilityMeasure (ProbabilityMeasure X))
    (hK : ∀ n Z, IsClosed Z → K n ⊆ Z →
      (ηs n : Measure (ProbabilityMeasure X)) Zᶜ = 0)
    {A : Set X} (hA : ∀ μ : ProbabilityMeasure X, NullMeasurableSet A (μ : Measure X))
    (hDet : ∀ (n : ℕ → ℕ) (u : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X),
      Tendsto n atTop atTop → (∀ m, u m ∈ K (n m)) → Tendsto u atTop (𝓝 ν) →
      (ν : Measure X) A = 0) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ ∧
      Tendsto (fun n => probabilityLawBarycenter (ηs (φ n))) atTop (𝓝 μ) ∧
      (μ : Measure X) A = 0 := by
  have hCompact : IsCompact
      {η : ProbabilityMeasure (ProbabilityMeasure X) |
        ∀ _ : ℕ, η Cᶜ ≤ 0} :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (K := fun _ => C) tendsto_const_nhds (fun _ => hC) (Or.inr monotone_const)
  have hRange (n : ℕ) : ηs n ∈
      {η : ProbabilityMeasure (ProbabilityMeasure X) |
        ∀ _ : ℕ, η Cᶜ ≤ 0} := by
    have hZero : (ηs n : Measure (ProbabilityMeasure X)) Cᶜ = 0 :=
      hK n C hC.isClosed (hKC n)
    intro _
    apply le_of_eq
    apply ENNReal.coe_eq_zero.mp
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hZero]
  obtain ⟨η, _, φ, hφ, hη⟩ := hCompact.tendsto_subseq hRange
  have hLimit : Tendsto (fun n => probabilityLawBarycenter (ηs (φ n))) atTop
      (𝓝 (probabilityLawBarycenter η)) :=
    (continuous_probabilityLawBarycenter.tendsto η).comp hη
  refine ⟨φ,probabilityLawBarycenter η,hφ,hLimit,?_⟩
  apply probabilityLawBarycenter_null_of_ae_nullMeasurable η (hA _)
  filter_upwards [ae_limit_law_deterministic_sequence_of_closed_support
    (K ∘ φ) (ηs ∘ φ) η hη (fun n => hK (φ n))] with ν hν
  obtain ⟨n,u,hn,hu,huv⟩ := hν
  exact hDet (φ ∘ n) u ν (hφ.tendsto_atTop.comp hn) hu huv

/-- Compactness of the possible rooted laws suffices for the N.2 mixture
argument. Only convergence of the average rooted laws is needed. -/
theorem dense_endpoint_mixture_limit_null_of_closed_support
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] [MeasurableSpace (ProbabilityMeasure X)]
    [BorelSpace (ProbabilityMeasure X)] [HasOuterApproxClosed (ProbabilityMeasure X)]
    [FirstCountableTopology (ProbabilityMeasure X)] [T2Space (ProbabilityMeasure X)]
    [FirstCountableTopology (ProbabilityMeasure (ProbabilityMeasure X))]
    (K : ℕ → Set (ProbabilityMeasure X)) {C : Set (ProbabilityMeasure X)}
    (hC : IsCompact C) (hKC : ∀ n, K n ⊆ C)
    (ηs : ℕ → ProbabilityMeasure (ProbabilityMeasure X)) (μ : ProbabilityMeasure X)
    (hMix : Tendsto (fun n => probabilityLawBarycenter (ηs n)) atTop (𝓝 μ))
    (hK : ∀ n Z, IsClosed Z → K n ⊆ Z →
      (ηs n : Measure (ProbabilityMeasure X)) Zᶜ = 0)
    {A : Set X} (hA : MeasurableSet A)
    (hDet : ∀ (n : ℕ → ℕ) (u : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X),
      Tendsto n atTop atTop → (∀ m, u m ∈ K (n m)) → Tendsto u atTop (𝓝 ν) →
      (ν : Measure X) A = 0) :
    (μ : Measure X) A = 0 := by
  obtain ⟨φ,μ',hφ,hLim,hNull⟩ :=
    exists_dense_endpoint_mixture_limit_null_of_closed_support K hC hKC ηs hK
      (fun _ => hA.nullMeasurableSet) hDet
  have he : μ = μ' := tendsto_nhds_unique (hMix.comp hφ.tendsto_atTop) hLim
  exact he.symm ▸ hNull

/-- The compact mixture argument with almost-everywhere realization. -/
theorem dense_endpoint_mixture_limit_null_of_deterministic_limits
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] [MeasurableSpace (ProbabilityMeasure X)]
    [BorelSpace (ProbabilityMeasure X)] [HasOuterApproxClosed (ProbabilityMeasure X)]
    [FirstCountableTopology (ProbabilityMeasure X)] [T2Space (ProbabilityMeasure X)]
    [FirstCountableTopology (ProbabilityMeasure (ProbabilityMeasure X))]
    (K : ℕ → Set (ProbabilityMeasure X)) {C : Set (ProbabilityMeasure X)}
    (hC : IsCompact C) (hKC : ∀ n, K n ⊆ C)
    (ηs : ℕ → ProbabilityMeasure (ProbabilityMeasure X)) (μ : ProbabilityMeasure X)
    (hMix : Tendsto (fun n => probabilityLawBarycenter (ηs n)) atTop (𝓝 μ))
    (hK : ∀ n, ∀ᵐ ν ∂(ηs n : Measure (ProbabilityMeasure X)), ν ∈ K n)
    {A : Set X} (hA : MeasurableSet A)
    (hDet : ∀ (n : ℕ → ℕ) (u : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X),
      Tendsto n atTop atTop → (∀ m, u m ∈ K (n m)) → Tendsto u atTop (𝓝 ν) →
      (ν : Measure X) A = 0) :
    (μ : Measure X) A = 0 :=
  dense_endpoint_mixture_limit_null_of_closed_support K hC hKC ηs μ hMix
    (fun n _ _ hZ => ae_iff.mp ((hK n).mono fun _ hν => hZ hν)) hA hDet

end WP.V5.Local.ConformalWitness.DenseEndpoint
