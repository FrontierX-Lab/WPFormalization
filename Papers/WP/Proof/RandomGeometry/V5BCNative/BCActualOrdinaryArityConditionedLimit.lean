import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityLengthMixture
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryLeafResidualTight
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityUniformEndpointLimit

/-! The original angular child arity path converges at fixed physical leaf
count. The joint length/leaf bridge limit is averaged using the exact
conditional masses and the tightness of the actual red-leaf residual. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common Common.Followup VertexRoot StarFactor WP.V5.Brownian.BC.Geometry

private abbrev Path := C(Icc (0 : ℝ) 1, ℝ)
private abbrev wordLength (t : FiniteTree) : ℕ := (ordinaryMarkedWordReadout t).length

private theorem measurable_wordLength : Measurable wordLength :=
  (measurable_of_countable List.length).comp measurable_ordinaryMarkedWordReadout

private theorem conditioned_leaf_count (leaves : ℕ) :
    ∀ᵐ t ∂ChildLaw.conditionedChild leaves, t.1.numLeaves = leaves := by
  unfold ChildLaw.conditionedChild
  exact Measure.ae_smul_measure (ae_restrict_mem (ChildLaw.measurableSet_childSize leaves)) _

private theorem conditioned_wordLength_ge (leaves : ℕ) :
    ∀ᵐ t ∂ChildLaw.conditionedChild leaves, leaves ≤ wordLength t := by
  let ν := ChildLaw.conditionedChild leaves
  have hZero (n : Fin leaves) : ν {t | wordLength t = n.val} = 0 := by
    have hMeas : MeasurableSet {t : FiniteTree | wordLength t = n.val} :=
      measurable_wordLength (measurableSet_singleton n.val)
    change ((ordinaryLeafMass leaves)⁻¹ • ordinaryChildLaw.restrict
      {t | t.1.numLeaves = leaves}) {t | wordLength t = n.val} = 0
    rw [Measure.smul_apply, Measure.restrict_apply hMeas]
    change (ordinaryLeafMass leaves)⁻¹ *
      criticalTreeMeasure (Real.pi / 2)
        {t | (ordinaryMarkedWordReadout t).length = n.val ∧ t.1.numLeaves = leaves} = 0
    rw [originalOrdinaryMarked_length_leaves_zero_of_lt n.isLt, mul_zero]
  apply ae_iff.mpr
  have hEq : {t : FiniteTree | ¬ leaves ≤ wordLength t} =
      ⋃ n : Fin leaves, {t | wordLength t = n.val} := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion, not_le]
    exact ⟨fun h => ⟨⟨wordLength t, h⟩, rfl⟩, fun ⟨n, hn⟩ => hn.symm ▸ n.isLt⟩
  rw [hEq, measure_iUnion_null_iff]
  exact hZero

private theorem norm_arity_test_le (q : ProbabilityMeasure Path) (f : Path →ᵇ ℝ) :
    ‖∫ x, f x ∂(q : Measure Path)‖ ≤ ‖f‖ := by
  simpa using (norm_integral_le_of_norm_le_const (μ := (q : Measure Path))
    (Eventually.of_forall f.norm_coe_le_norm))

private theorem arity_test_mixture (p : ProbabilityMeasure Path) (f : Path →ᵇ ℝ)
    (leaves : ℕ) (hLeaves : 0 < leaves) :
    (∫ x, f x ∂((ChildLaw.conditionedChild leaves).map originalOrdinaryTreeArityPath)) =
      ∫ t, (∫ x, f x ∂(actualMarkedBridgeCycleArityProbability p (wordLength t)
        (-1, (leaves : ℤ)) : Measure Path)) ∂ChildLaw.conditionedChild leaves := by
  let ν := ChildLaw.conditionedChild leaves
  let K (n : ℕ) : ProbabilityMeasure Path :=
    actualMarkedBridgeCycleArityProbability p n (-1, (leaves : ℤ))
  let E (n : ℕ) := ∫ x, f x ∂(K n : Measure Path)
  let _ := ChildLaw.conditionedChild_probability leaves hLeaves
  let _ : IsProbabilityMeasure (ν.map originalOrdinaryTreeArityPath) :=
    (Measure.isProbabilityMeasure_map_iff
      measurable_originalOrdinaryTreeArityPath.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (ν.map wordLength) :=
    (Measure.isProbabilityMeasure_map_iff measurable_wordLength.aemeasurable).2 inferInstance
  have hM : ν.map originalOrdinaryTreeArityPath =
      Measure.sum (fun n => ν {t | wordLength t = n} • (K n : Measure Path)) :=
    originalOrdinaryTreeArityPath_conditionedChild_mixture p leaves hLeaves
  have hf : Integrable f (ν.map originalOrdinaryTreeArityPath) :=
    Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
      (Eventually.of_forall f.norm_coe_le_norm)
  have hE : Integrable E (ν.map wordLength) :=
    Integrable.of_bound (measurable_of_countable E).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun n => norm_arity_test_le (K n) f)
  change (∫ x, f x ∂ν.map originalOrdinaryTreeArityPath) = ∫ t, E (wordLength t) ∂ν
  rw [← integral_map measurable_wordLength.aemeasurable hE.aestronglyMeasurable,
    integral_countable hE, hM, integral_sum_measure (hM ▸ hf)]
  apply tsum_congr
  intro n
  rw [integral_smul_measure, measureReal_def,
    Measure.map_apply measurable_wordLength (measurableSet_singleton n)]
  rfl

private theorem scaled_endpoint_eq_residual (leaves : ℕ) (t : FiniteTree)
    (hL : t.1.numLeaves = leaves) :
    (actualMarkedBridgeScaledEndpoint (wordLength t) (-1, (leaves : ℤ))).2 =
      originalOrdinaryMarkedScaledRedResidual t := by
  simp [actualMarkedBridgeScaledEndpoint, originalOrdinaryMarkedScaledRedResidual,
    ordinaryMarkedLeafResidual, hL, div_eq_inv_mul, smul_eq_mul]

/-- All bounded continuous tests of the original arity path under exact
leaf conditioning converge to the tests of the actual scaled excursion. -/
theorem originalOrdinaryTreeArityPath_conditionedChild_integral_limit
    (p : ProbabilityMeasure Path) (f : Path →ᵇ ℝ) :
    Tendsto (fun leaves => ∫ x, f x
      ∂((ChildLaw.conditionedChild leaves).map originalOrdinaryTreeArityPath)) atTop
      (𝓝 (∫ x, f x ∂(actualArityRadialExcursionProbability : Measure Path))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := 2 * ‖f‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨B, _, hTail⟩ := originalOrdinaryMarked_leafResidual_conditioned_tight
    (ε / (3 * C)) (div_pos hε (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (actualMarkedBridgeCycleArity_radial_test_uniform p f B (ε / 3) (by positivity))
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop N, hTail]
    with leaves hLeaves hl hTail
  let ν := ChildLaw.conditionedChild leaves
  let _ := ChildLaw.conditionedChild_probability leaves hLeaves
  let K (n : ℕ) : ProbabilityMeasure Path :=
    actualMarkedBridgeCycleArityProbability p n (-1, (leaves : ℤ))
  let L := ∫ x, f x ∂(actualArityRadialExcursionProbability : Measure Path)
  let E (t : FiniteTree) := ∫ x, f x ∂(K (wordLength t) : Measure Path)
  let G (t : FiniteTree) := E t - L
  let T : Set FiniteTree := {t | B ≤ |originalOrdinaryMarkedScaledRedResidual t|}
  have hTm : MeasurableSet T :=
    measurableSet_le measurable_const measurable_originalOrdinaryMarkedScaledRedResidual.abs
  have hBound (t : FiniteTree) : ‖G t‖ ≤ C :=
    (norm_sub_le _ _).trans
      (by linarith [norm_arity_test_le (K (wordLength t)) f,
        norm_arity_test_le actualArityRadialExcursionProbability f])
  have hGmeas : Measurable G :=
    ((measurable_of_countable (fun n => ∫ x, f x ∂(K n : Measure Path))).comp
      measurable_wordLength).sub_const _
  have hGint : Integrable G ν := Integrable.of_bound hGmeas.aestronglyMeasurable C
    (Eventually.of_forall hBound)
  have hEint : Integrable E ν :=
    Integrable.of_bound ((measurable_of_countable (fun n => ∫ x, f x ∂(K n : Measure Path))).comp
      measurable_wordLength).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun t => norm_arity_test_le (K (wordLength t)) f)
  have hIn : ‖∫ t in Tᶜ, G t ∂ν‖ ≤ ε / 3 := by
    refine (norm_setIntegral_le_of_norm_le_const_ae (C := ε / 3) (measure_lt_top ν Tᶜ) ?_).trans ?_
    · filter_upwards [ae_restrict_mem hTm.compl,
        ae_restrict_of_ae (conditioned_leaf_count leaves),
        ae_restrict_of_ae (conditioned_wordLength_ge leaves)] with t ht htLeaf htLength
      have hB : |(actualMarkedBridgeScaledEndpoint (wordLength t) (-1, (leaves : ℤ))).2| ≤ B := by
        rw [scaled_endpoint_eq_residual leaves t htLeaf]
        exact le_of_lt (lt_of_not_ge ht)
      exact (hN _ (hl.trans htLength) _ hB).le
    · calc
        _ ≤ ε / 3 * ν.real univ :=
          mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) (by positivity)
        _ = _ := by simp [ν, measureReal_def]
  have hOut : ‖∫ t in T, G t ∂ν‖ ≤ ε / 3 := by
    calc
      _ ≤ C * ν.real T :=
        norm_setIntegral_le_of_norm_le_const (measure_lt_top ν T) (fun t _ => hBound t)
      _ ≤ C * (ε / (3 * C)) := mul_le_mul_of_nonneg_left hTail hC.le
      _ = _ := by field_simp
  have hDiff : (∫ t, G t ∂ν) = (∫ t, E t ∂ν) - L := by
    change (∫ t, E t - L ∂ν) = _
    rw [integral_sub hEint (integrable_const _), integral_const]
    simp [ν, measureReal_def]
  rw [arity_test_mixture p f leaves hLeaves, dist_eq_norm, ← hDiff,
    ← integral_add_compl hTm hGint]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- The arity path probability law on the true ordinary tree at fixed
positive leaf count. -/
def originalOrdinaryLeafConditionedArity (leaves : ℕ) (hLeaves : 0 < leaves) :
    ProbabilityMeasure Path := by
  let ν := ChildLaw.conditionedChild leaves
  let _ := ChildLaw.conditionedChild_probability leaves hLeaves
  exact ⟨ν.map originalOrdinaryTreeArityPath, (Measure.isProbabilityMeasure_map_iff
    measurable_originalOrdinaryTreeArityPath.aemeasurable).2 inferInstance⟩

/-- As the positive leaf count goes to infinity, the actual arity path
law converges weakly to the scaled radial excursion. -/
theorem originalOrdinaryLeafConditionedArity_weak_limit (p : ProbabilityMeasure Path) :
    Tendsto (fun n : ℕ => originalOrdinaryLeafConditionedArity (n + 1) (Nat.succ_pos n))
      atTop (𝓝 actualArityRadialExcursionProbability) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).2
  intro f
  have hShift : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    exact tendsto_atTop_mono (fun n => Nat.le_add_right n 1) tendsto_id
  exact (originalOrdinaryTreeArityPath_conditionedChild_integral_limit p f).comp hShift

end WP.V5.Brownian.BC.OrdinaryOffspring
