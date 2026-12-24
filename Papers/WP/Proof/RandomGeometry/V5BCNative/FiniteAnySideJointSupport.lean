import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestAssemblyBorel
import Papers.WP.Proof.RandomGeometry.V5BCNative.AreaPointAugmentation.PointMeasurable
import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeLawClosure.NativeRN
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGeometry.FiniteSupport

/-! An actual Borel joint law from the original conditioned finite forest,
with each physical leaf root given equal weight. The forest marginal and
the exact full deterministic representation hold unconditionally. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteAnySideBaseProposal

open MeasureTheory Set Common VertexRoot FiniteUniformRootMark FiniteAnySidePriorProposal
open FiniteForestCoding RootPrefixGeometry
open scoped ENNReal

def uniformForestCycle (N : ℕ) : Measure (Fin (N+1)) :=
  (N+1 : ℝ≥0∞)⁻¹ • Measure.count

private theorem uniformForestCycle_probability (N : ℕ) :
    IsProbabilityMeasure (uniformForestCycle N) := by
  constructor
  rw [uniformForestCycle,Measure.smul_apply,Measure.count_univ]
  simp only [ENat.card_eq_coe_fintype_card,Fintype.card_fin,ENat.toENNReal_coe,smul_eq_mul]
  have h0 : (((N+1 : ℕ) : ℝ≥0∞)) ≠ 0 := by positivity
  simpa only [Nat.cast_add,Nat.cast_one] using
    ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top (N+1))

private theorem authorConditionedForestLaw_probability (n : ℕ) (hn : 2 ≤ n) :
    IsProbabilityMeasure (authorConditionedForestLaw n) := by
  rw [actual_author_conditionedForestLaw]
  letI : IsProbabilityMeasure ordinaryChildLaw :=
    CriticalNormalization.actual_criticalTreeMeasure_probability _ halfType.property
  exact StarFactor.finiteConditionedForestLaw_probability n NativeQ.raw_biased_mass_ne_zero
    NativeLawClosure.native_biased_mass_ne_top (NativeLawClosure.native_rootNormalizer_pos n hn).ne'

def cyclicForestReadout (N : ℕ) (p : FiniteForestSeed × Fin (N+1)) : MarkedCode × FiniteForestSeed :=
  ((cyclicMarkedCode^[p.2.val]) (fullForestMarkedCode p.1),p.1)

theorem measurable_cyclicForestReadout (N : ℕ) : Measurable (cyclicForestReadout N) := by
  apply measurable_from_prod_countable_left
  intro n
  exact ((measurable_cyclicMarkedCode.iterate n.val).comp measurable_fullForestMarkedCode).prodMk
    measurable_id

def finiteAnySideCandidateJoint (N : ℕ) : Measure (MarkedCode × FiniteForestSeed) :=
  ((authorConditionedForestLaw (N+1)).prod (uniformForestCycle N)).map (cyclicForestReadout N)

theorem finiteAnySideCandidateJoint_probability (N : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure (finiteAnySideCandidateJoint N) := by
  letI := authorConditionedForestLaw_probability (N+1) (by omega)
  letI := uniformForestCycle_probability N
  unfold finiteAnySideCandidateJoint
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_cyclicForestReadout N).aemeasurable).mpr inferInstance

theorem finiteAnySideCandidateJoint_snd (N : ℕ) :
    (finiteAnySideCandidateJoint N).map Prod.snd = authorConditionedForestLaw (N+1) := by
  letI := uniformForestCycle_probability N
  unfold finiteAnySideCandidateJoint
  rw [Measure.map_map measurable_snd (measurable_cyclicForestReadout N)]
  change ((authorConditionedForestLaw (N+1)).prod (uniformForestCycle N)).map Prod.fst = _
  rw [Measure.map_fst_prod,measure_univ,one_smul]

private theorem cyclicMarkedCode_iterate_forestBase (n : ℕ) (q : MarkedCode) (d : FiniteForestSeed)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hd : FiniteMarkedForestBaseRepresents q d) :
    FiniteMarkedForestBaseRepresents ((cyclicMarkedCode^[n]) q) d := by
  induction n generalizing q with
  | zero => exact hd
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ ((CyclicReroot.successorCoordinates_free_iff _ _).mpr hq)
      (cyclicMarkedCode_forestBase q d hq hd)

theorem finiteAnySideCandidateJoint_ae_representation (N : ℕ) :
    ∀ᵐ p ∂finiteAnySideCandidateJoint N, FiniteMarkedForestBaseRepresents p.1 p.2 := by
  let μ := authorConditionedForestLaw (N+1)
  let ν := uniformForestCycle N
  letI := uniformForestCycle_probability N
  let Good (p : MarkedCode × FiniteForestSeed) :=
    ForestCellSupport p.2 ∧
      ∃ k : Fin (N+1), p.1 = (cyclicMarkedCode^[k.val]) (fullForestMarkedCode p.2)
  have hGood : MeasurableSet {p | Good p} := by
    apply measurableSet_setOfPred.mpr
    apply (measurableSet_forestCellSupport.mem.comp measurable_snd).and
    apply Measurable.exists
    intro k
    exact (measurableSet_eq_fun measurable_fst
      (((measurable_cyclicMarkedCode.iterate k.val).comp measurable_fullForestMarkedCode).comp
        measurable_snd)).mem
  have hForest : ∀ᵐ d ∂μ, ForestCellSupport d := by
    rw [show μ = finiteConditionedForestLaw (N+1) from actual_author_conditionedForestLaw (N+1)]
    exact actual_finiteConditionedForestLaw_ae_support (N+1)
  have hSource := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hForest
  have hPush : ∀ᵐ p ∂finiteAnySideCandidateJoint N, Good p := by
    apply (ae_map_iff (measurable_cyclicForestReadout N).aemeasurable hGood).mpr
    filter_upwards [hSource] with p hp
    exact ⟨hp,p.2,rfl⟩
  filter_upwards [hPush] with p ⟨hP,k,hk⟩
  rw [hk]
  exact cyclicMarkedCode_iterate_forestBase k.val _ _
    (fullForestTree_strict p.2 hP.1 hP.2)
    (fullForestMarkedCode_represents p.2 hP.1 hP.2)

/-- The exact remaining finite-any-side identity is the first marginal of
this Borel law. The original conditioned forest marginal and all actual
marked forest relations are proved by the deterministic assembly. -/
theorem finiteAnySideBase_of_candidate_first_marginal
    (hf : ∀ N : ℕ, 0 < N →
      (finiteAnySideCandidateJoint N).map Prod.fst = markedCodeLaw 0 N) :
    PriorFiniteAnySideBaseRecipe := by
  intro N hN
  exact ⟨finiteAnySideCandidateJoint N,finiteAnySideCandidateJoint_probability N hN,hf N hN,
    finiteAnySideCandidateJoint_snd N,finiteAnySideCandidateJoint_ae_representation N⟩

end WP.V5.Brownian.BC.FiniteAnySideBaseProposal
