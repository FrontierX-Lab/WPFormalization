import Papers.WP.Proof.Probability.PoissonLawUniqueness
import Papers.WP.Proof.Probability.PointMeasureRestriction

/-! Simplicity on the actual lcsc carrier follows locally from the finite iid
construction. Compact restrictions preserve the diffuse intensity. -/
noncomputable section
set_option autoImplicit false
namespace WP.Probability
open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal _root_.Topology

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

omit [LocallyCompactSpace E] in
private theorem finiteSample_injective_ae (P : ProbabilityMeasure E)
    [NullSingletonClass (P : Measure E)] (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => (P : Measure E)), Function.Injective x := by
  have hdiag : MeasurableSet {p : E × E | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hzero : (P : Measure E).prod P {p : E × E | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply hdiag]
    have he (p : E) : Prod.mk p ⁻¹' {q : E × E | q.1 = q.2} = {p} := by
      ext q
      simp [eq_comm]
    simp_rw [he,measure_singleton]
    simp
  have hi : iIndepFun (fun (i : Fin n) (x : Fin n → E) => x i)
      (Measure.pi (fun _ : Fin n => (P : Measure E))) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hpair (i j : Fin n) (hij : i ≠ j) :
      ∀ᵐ x ∂Measure.pi (fun _ : Fin n => (P : Measure E)), x i ≠ x j := by
    have hm := (hi.indepFun hij).map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    simp only [(measurePreserving_eval (fun _ : Fin n => (P : Measure E)) i).map_eq,
      (measurePreserving_eval (fun _ : Fin n => (P : Measure E)) j).map_eq] at hm
    have hz := congrArg (fun μ : Measure (E × E) => μ {p | p.1 = p.2}) hm
    rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hdiag,
      hzero] at hz
    apply ae_iff.mpr
    simpa only [Set.preimage_ofPred_eq,not_not] using hz
  have hAll : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => (P : Measure E)),
      ∀ i j, i ≠ j → x i ≠ x j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases h : i = j
    · exact Filter.Eventually.of_forall fun _ hh => (hh h).elim
    · exact (hpair i j h).mono fun _ hx _ => hx
  exact hAll.mono fun _ hx i j he => by
    by_contra hn
    exact hx i j hn he

private def finiteSimpleConfigurations (E : Type*) [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E] :
    Set (PointMeasure E) :=
  ⋃ n : ℕ, finiteSamplePointMeasure '' {x : Fin n → E | Function.Injective x}

private theorem finiteSimpleConfigurations_measurable : MeasurableSet (finiteSimpleConfigurations E) := by
  let : MetrizableSpace (PointMeasure E) := (pointMeasure_vague_metrizable_secondCountable E).1
  apply MeasurableSet.iUnion
  intro n
  have he : {x : Fin n → E | Function.Injective x} =
      {x | Pairwise (fun i j => x i ≠ x j)} := by
    ext x
    exact ⟨fun h _ _ hn hh => hn (h hh),
      fun h i j hh => by by_contra hn; exact h hn hh⟩
  have ho : IsOpen {x : Fin n → E | Function.Injective x} := by
    rw [he]
    simp only [Pairwise,ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro _
    exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  let : LocallyCompactSpace {x : Fin n → E | Function.Injective x} := ho.locallyCompactSpace
  have hs : IsSigmaCompact {x : Fin n → E | Function.Injective x} :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K,hK,hcover⟩ := hs.image (finiteSamplePointMeasure_continuous n)
  rw [←hcover]
  exact MeasurableSet.iUnion fun k => (hK k).measurableSet

private theorem finiteSimpleConfigurations_singleton_le_one {ξ : PointMeasure E}
    (hξ : ξ ∈ finiteSimpleConfigurations E) (t : E) : ξ.toMeasure {t} ≤ 1 := by
  classical
  obtain ⟨n,x,hx,rfl⟩ := mem_iUnion.mp hξ
  have hx' : Function.Injective x := hx
  change (∑ i, Measure.dirac (x i)) {t} ≤ 1
  rw [Measure.finsetSum_apply]
  by_cases h : ∃ i, x i = t
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton t),hi]
    · intro j _ hji
      have hj : x j ≠ t := fun hj => hji (hx' (hj.trans hi.symm))
      simp [Measure.dirac_apply' _ (measurableSet_singleton t),hj]
    · simp
  · have hz (i : Fin n) : x i ≠ t := fun hi => h ⟨i,hi⟩
    simp [Measure.dirac_apply' _ (measurableSet_singleton t),hz]

private theorem finiteSampleLaw_mem_simple_ae (P : ProbabilityMeasure E)
    [NullSingletonClass (P : Measure E)] (n : ℕ) :
    ∀ᵐ ξ ∂(finiteSampleLaw P n : Measure (PointMeasure E)), ξ ∈ finiteSimpleConfigurations E := by
  change ∀ᵐ ξ ∂(Measure.pi (fun _ : Fin n => (P : Measure E))).map finiteSamplePointMeasure,
    ξ ∈ finiteSimpleConfigurations E
  apply (ae_map_iff (finiteSamplePointMeasure_continuous n).measurable.aemeasurable
    finiteSimpleConfigurations_measurable).mpr
  exact (finiteSample_injective_ae P n).mono fun x hx => mem_iUnion.mpr ⟨n,mem_image_of_mem _ hx⟩

private theorem finiteIntensityPoissonLaw_singleton_le_one_ae (ν : Measure E)
    [IsFiniteMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ ξ ∂(finiteIntensityPoissonLaw ν : Measure (PointMeasure E)),
      ∀ t : E, ξ.toMeasure {t} ≤ 1 := by
  suffices h : ∀ᵐ ξ ∂(finiteIntensityPoissonLaw ν : Measure (PointMeasure E)),
      ξ ∈ finiteSimpleConfigurations E by
    exact h.mono fun _ hx => finiteSimpleConfigurations_singleton_le_one hx
  by_cases h0 : ν univ = 0
  · simp only [finiteIntensityPoissonLaw,h0,↓reduceDIte,emptyPointProcessLaw]
    apply (ae_dirac_iff finiteSimpleConfigurations_measurable).mpr
    refine mem_iUnion.mpr ⟨0, (fun i : Fin 0 => Fin.elim0 i), ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · exact finiteSamplePointMeasure_zero _
  · simp only [finiteIntensityPoissonLaw,dite_eq_right h0]
    let P : ProbabilityMeasure E := normalizedFiniteIntensity ν h0
    let : NullSingletonClass (P : Measure E) := ⟨fun t => by
      change ((ν univ)⁻¹ • ν) {t} = 0
      simp [Measure.smul_apply]⟩
    change ∀ᵐ ξ ∂(finitePoissonPointMeasureLaw (ν univ).toNNReal P : Measure (PointMeasure E)),
      ξ ∈ finiteSimpleConfigurations E
    apply ae_iff.mpr
    change ((poissonMeasure (ν univ).toNNReal).bind
      (fun n => (finiteSampleLaw P n : Measure (PointMeasure E))))
        (finiteSimpleConfigurations E)ᶜ = 0
    rw [Measure.bind_apply finiteSimpleConfigurations_measurable.compl (measurable_of_countable _).aemeasurable]
    have hz (n : ℕ) : (finiteSampleLaw P n : Measure (PointMeasure E))
        (finiteSimpleConfigurations E)ᶜ = 0 := ae_iff.mp (finiteSampleLaw_mem_simple_ae P n)
    simp_rw [hz]
    simp

/-- A diffuse locally finite intensity gives a simple Poisson point measure,
simultaneously at every point, by countably many finite restrictions. -/
theorem poisson_singleton_le_one_ae (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E ν Q)
    [NullSingletonClass ν] :
    ∀ᵐ ξ ∂(Q : Measure (PointMeasure E)), ∀ t : E, ξ.toMeasure {t} ≤ 1 := by
  let K := CompactExhaustion.choice E
  have hRestr (n : ℕ) :
      ∀ᵐ ξ ∂(Q : Measure (PointMeasure E)),
        ∀ t : E, (pointMeasureRestrict (K n) (K.isCompact n).measurableSet ξ).toMeasure {t} ≤ 1 := by
    let hMeas := (K.isCompact n).measurableSet
    let R := pointMeasureRestrictionLaw (K n) hMeas Q
    let : IsFiniteMeasure (ν.restrict (K n)) :=
      isFiniteMeasure_restrict.mpr ((K.isCompact n).measure_lt_top (μ := ν)).ne
    let : NullSingletonClass (ν.restrict (K n)) := ⟨fun t => by
      exact le_antisymm (by simpa only [measure_singleton] using
        (Measure.restrict_le_self (μ := ν) (s := K n)) {t}) bot_le⟩
    have he : R = finiteIntensityPoissonLaw (ν.restrict (K n)) :=
      poissonPointProcessLaw_eq_finiteIntensityPoissonLaw _ _
        (pointMeasureRestrictionLaw_isPoisson ν Q hQ (K n) hMeas)
    have hh : ∀ᵐ ξ ∂(R : Measure (PointMeasure E)), ∀ t : E, ξ.toMeasure {t} ≤ 1 :=
      he ▸ finiteIntensityPoissonLaw_singleton_le_one_ae (ν.restrict (K n))
    exact ae_of_ae_map (measurable_pointMeasureRestrict (K n) hMeas).aemeasurable hh
  filter_upwards [ae_all_iff.mpr hRestr] with ξ hξ t
  have hCover : t ∈ ⋃ n, K n := by rw [K.iUnion_eq]; exact mem_univ _
  obtain ⟨n,hn⟩ := mem_iUnion.mp hCover
  have he : ({t} : Set E) ∩ K n = {t} := inter_eq_left.mpr (singleton_subset_iff.mpr hn)
  have hh := hξ n t
  change (ξ.toMeasure.restrict (K n)) {t} ≤ 1 at hh
  rwa [Measure.restrict_apply (measurableSet_singleton t),he] at hh

end WP.Probability
