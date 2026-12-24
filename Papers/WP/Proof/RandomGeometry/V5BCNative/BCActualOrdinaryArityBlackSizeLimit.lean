import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityConditionedLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryBlackSizeRedResidual

/-! The original ordinary arity path converges at a fixed number of black
vertices, integrating the true red endpoint against its own tight law. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common Common.Followup VertexRoot StarFactor WP.V5.Brownian.BC.Geometry

private abbrev Path := C(Icc (0 : ℝ) 1, ℝ)
private abbrev N (t : FiniteTree) := (ordinaryMarkedWordReadout t).length

/-- Under fixed black size, the actual complete angular arity law is the
mixture of its exact cyclic bridge laws over the true physical leaf count. -/
theorem originalOrdinaryTreeArityPath_conditionedBlackSize_mixture
    (p : ProbabilityMeasure Path) (n : ℕ) :
    (originalOrdinaryCriticalBlackSizeLaw n).map originalOrdinaryTreeArityPath =
      Measure.sum fun l : ℕ =>
        originalOrdinaryCriticalBlackSizeLaw n {t | t.1.numLeaves = l} •
          (actualMarkedBridgeCycleArityProbability p n (-1,l) : Measure Path) := by
  let μ := criticalTreeMeasure (Real.pi / 2)
  let B : Set FiniteTree := {t | N t = n}
  let ν := originalOrdinaryCriticalBlackSizeLaw n
  let E (l : ℕ) : Set FiniteTree := {t | t.1.numLeaves = l}
  have hE (l : ℕ) : MeasurableSet (E l) := ChildLaw.measurableSet_childSize l
  have hDisj : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun t hi hj => hij (hi.symm.trans hj)
  have hAll : (⋃ l : ℕ, E l) = univ := by
    ext t
    exact iff_of_true (mem_iUnion.mpr ⟨t.1.numLeaves,rfl⟩) trivial
  have hPart : ν = Measure.sum (fun l : ℕ => ν.restrict (E l)) := by
    rw [← Measure.restrict_iUnion hDisj hE,hAll,Measure.restrict_univ]
  have hBranch (l : ℕ) :
      (ν.restrict (E l)).map originalOrdinaryTreeArityPath =
        ν (E l) • (actualMarkedBridgeCycleArityProbability p n (-1,l) : Measure Path) := by
    by_cases h : l = 0
    · subst l
      have hEmpty : E 0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht =>
        t.1.numLeaves_pos.ne' ht
      rw [hEmpty,Measure.restrict_empty,Measure.map_zero,measure_empty,zero_smul]
    · have hl : 0 < l := Nat.pos_of_ne_zero h
      change (((μ B)⁻¹ • μ.restrict B).restrict (E l)).map originalOrdinaryTreeArityPath =
        (((μ B)⁻¹ • μ.restrict B) (E l)) • _
      rw [Measure.restrict_smul,Measure.restrict_restrict (hE l),
        Measure.map_smul _ measurable_originalOrdinaryTreeArityPath.aemeasurable,
        Measure.smul_apply,Measure.restrict_apply (hE l)]
      have hSet : E l ∩ B = {t : FiniteTree | N t = n ∧ t.1.numLeaves = l} := inter_comm _ _
      let W : Set FiniteTree := {t | N t = n ∧ t.1.numLeaves = l}
      have hFibre : (μ.restrict W).map originalOrdinaryTreeArityPath =
          μ W • (actualMarkedBridgeCycleArityProbability p n (-1,l) : Measure Path) :=
        originalOrdinaryArityPath_restrict_length_leaves p l n hl
      change (μ B)⁻¹ • (μ.restrict (E l ∩ B)).map originalOrdinaryTreeArityPath =
        (((μ B)⁻¹ • μ (E l ∩ B)) : ℝ≥0∞) • _
      rw [show E l ∩ B = W from hSet,hFibre,smul_smul]
      rfl
  ext U hU
  rw [Measure.map_apply measurable_originalOrdinaryTreeArityPath hU,Measure.sum_apply _ hU]
  have hU' : MeasurableSet (originalOrdinaryTreeArityPath ⁻¹' U) :=
    measurable_originalOrdinaryTreeArityPath hU
  have hEval := congrArg (fun m : Measure FiniteTree => m (originalOrdinaryTreeArityPath ⁻¹' U))
    hPart
  rw [Measure.sum_apply _ hU'] at hEval
  rw [hEval]
  apply tsum_congr
  intro l
  rw [← Measure.map_apply measurable_originalOrdinaryTreeArityPath hU,hBranch]

private theorem norm_arity_test_integral_le (q : ProbabilityMeasure Path) (f : Path →ᵇ ℝ) :
    ‖∫ x, f x ∂(q : Measure Path)‖ ≤ ‖f‖ := by
  simpa using norm_integral_le_of_norm_le_const (μ := (q : Measure Path))
    (Eventually.of_forall f.norm_coe_le_norm)

private theorem blackSizeArity_test_mixture (p : ProbabilityMeasure Path) (f : Path →ᵇ ℝ)
    (n : ℕ) (hn : 0 < n) :
    (∫ x, f x ∂((originalOrdinaryCriticalBlackSizeLaw n).map originalOrdinaryTreeArityPath)) =
      ∫ t, (∫ x, f x ∂(actualMarkedBridgeCycleArityProbability p n
        (-1,(t.1.numLeaves : ℤ)) : Measure Path)) ∂originalOrdinaryCriticalBlackSizeLaw n := by
  let ν := originalOrdinaryCriticalBlackSizeLaw n
  let H (t : FiniteTree) := t.1.numLeaves
  let K (l : ℕ) := actualMarkedBridgeCycleArityProbability p n (-1,(l : ℤ))
  let V (l : ℕ) := ∫ x, f x ∂(K l : Measure Path)
  let _ := originalOrdinaryCriticalBlackSizeLaw_probability n hn
  have hH : Measurable H := measurable_nonrootLeaves
  let _ : IsProbabilityMeasure (ν.map H) := (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2
    inferInstance
  let _ : IsProbabilityMeasure (ν.map originalOrdinaryTreeArityPath) :=
    (Measure.isProbabilityMeasure_map_iff
      measurable_originalOrdinaryTreeArityPath.aemeasurable).2 inferInstance
  have hMix := originalOrdinaryTreeArityPath_conditionedBlackSize_mixture p n
  have hf : Integrable f (ν.map originalOrdinaryTreeArityPath) :=
    Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
      (Eventually.of_forall f.norm_coe_le_norm)
  have hV : Integrable V (ν.map H) :=
    Integrable.of_bound (measurable_of_countable V).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun l => norm_arity_test_integral_le (K l) f)
  change (∫ x, f x ∂ν.map originalOrdinaryTreeArityPath) = ∫ t, V (H t) ∂ν
  rw [← integral_map hH.aemeasurable hV.aestronglyMeasurable,
    integral_countable hV,hMix,integral_sum_measure (hMix ▸ hf)]
  apply tsum_congr
  intro l
  rw [integral_smul_measure,measureReal_def,Measure.map_apply hH (measurableSet_singleton l)]
  rfl

/-- The true arity path of the fixed-black-size spatial tree converges
to the same scaled radial excursion as the fixed-physical-size arity path. -/
theorem originalOrdinaryTreeArityPath_conditionedBlackSize_integral_limit
    (p : ProbabilityMeasure Path) (f : Path →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f x
      ∂((originalOrdinaryCriticalBlackSizeLaw n).map originalOrdinaryTreeArityPath)) atTop
      (𝓝 (∫ x, f x ∂(actualArityRadialExcursionProbability : Measure Path))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := 2 * ‖f‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨B,_,hTail⟩ := originalOrdinaryBlackSize_redResidual_tight
    (ε / (3 * C)) (div_pos hε (by positivity))
  filter_upwards [eventually_gt_atTop 0,hTail,
    actualMarkedBridgeCycleArity_radial_test_uniform p f B (ε/3) (by positivity)]
    with n hn hTail' hUniform
  let ν := originalOrdinaryCriticalBlackSizeLaw n
  let _ := originalOrdinaryCriticalBlackSizeLaw_probability n hn
  let K (l : ℕ) := actualMarkedBridgeCycleArityProbability p n (-1,(l : ℤ))
  let L := ∫ x, f x ∂(actualArityRadialExcursionProbability : Measure Path)
  let V (t : FiniteTree) := ∫ x, f x ∂(K t.1.numLeaves : Measure Path)
  let G (t : FiniteTree) := V t - L
  let E : Set FiniteTree := {t | B ≤ |originalOrdinaryMarkedScaledRedResidual t|}
  have hSet : MeasurableSet E :=
    measurableSet_le measurable_const measurable_originalOrdinaryMarkedScaledRedResidual.abs
  have hLength : ∀ᵐ t ∂ν, N t = n := by
    change ∀ᵐ t ∂((criticalTreeMeasure (Real.pi / 2)) {t | N t = n})⁻¹ •
      (criticalTreeMeasure (Real.pi / 2)).restrict {t | N t = n}, N t = n
    exact Measure.ae_smul_measure (ae_restrict_mem
      ((measurable_of_countable List.length).comp measurable_ordinaryMarkedWordReadout
        (measurableSet_singleton n))) _
  have hV : Measurable V :=
    (measurable_of_countable (fun l => ∫ x, f x ∂(K l : Measure Path))).comp
      measurable_nonrootLeaves
  have hVbound (t : FiniteTree) : ‖V t‖ ≤ ‖f‖ := norm_arity_test_integral_le (K t.1.numLeaves) f
  have hGbound (t : FiniteTree) : ‖G t‖ ≤ C := (norm_sub_le _ _).trans
    (by linarith [hVbound t,norm_arity_test_integral_le actualArityRadialExcursionProbability f])
  have hGi : Integrable G ν := Integrable.of_bound
    (hV.sub_const _).aestronglyMeasurable C (Eventually.of_forall hGbound)
  have hVi : Integrable V ν :=
    Integrable.of_bound hV.aestronglyMeasurable ‖f‖ (Eventually.of_forall hVbound)
  have hInside : ‖∫ t in Eᶜ, G t ∂ν‖ ≤ ε/3 := by
    refine (norm_setIntegral_le_of_norm_le_const_ae (C := ε/3) (measure_lt_top ν Eᶜ) ?_).trans ?_
    · filter_upwards [ae_restrict_mem hSet.compl,ae_restrict_of_ae hLength] with t ht hN
      have hB : |(actualMarkedBridgeScaledEndpoint n (-1,(t.1.numLeaves : ℤ))).2| ≤ B := by
        have hEq : (actualMarkedBridgeScaledEndpoint n (-1,(t.1.numLeaves : ℤ))).2 =
            originalOrdinaryMarkedScaledRedResidual t := by
          simp [actualMarkedBridgeScaledEndpoint,originalOrdinaryMarkedScaledRedResidual,hN,
            ordinaryMarkedLeafResidual,div_eq_inv_mul,smul_eq_mul]
        rw [hEq]
        exact le_of_lt (lt_of_not_ge ht)
      exact (hUniform _ hB).le
    · calc
        _ ≤ ε / 3 * ν.real univ :=
          mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) (by positivity)
        _ = _ := by simp [measureReal_def]
  have hOutside : ‖∫ t in E, G t ∂ν‖ ≤ ε/3 := by
    calc
      _ ≤ C * ν.real E :=
        norm_setIntegral_le_of_norm_le_const (measure_lt_top ν E) (fun t _ => hGbound t)
      _ ≤ C * (ε / (3 * C)) := mul_le_mul_of_nonneg_left hTail' hC.le
      _ = _ := by field_simp
  have hDiff : (∫ t, G t ∂ν) = (∫ t, V t ∂ν) - L := by
    change (∫ t, V t - L ∂ν) = _
    rw [integral_sub hVi (integrable_const _),integral_const]
    simp [measureReal_def]
  rw [blackSizeArity_test_mixture p f n hn,dist_eq_norm,← hDiff,← integral_add_compl hSet hGi]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- The actual fixed-black-size arity probability. -/
def originalOrdinaryBlackSizeArityProbability (n : ℕ) (hn : 0 < n) : ProbabilityMeasure Path := by
  let ν := originalOrdinaryCriticalBlackSizeLaw n
  let _ := originalOrdinaryCriticalBlackSizeLaw_probability n hn
  exact ⟨ν.map originalOrdinaryTreeArityPath,(Measure.isProbabilityMeasure_map_iff
    measurable_originalOrdinaryTreeArityPath.aemeasurable).2 inferInstance⟩

/-- Weak convergence of the original black-size arity observation. -/
theorem originalOrdinaryBlackSizeArity_weak_limit (p : ProbabilityMeasure Path) :
    Tendsto (fun n : ℕ => originalOrdinaryBlackSizeArityProbability (n+1) (Nat.succ_pos n))
      atTop (𝓝 actualArityRadialExcursionProbability) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).2
  intro f
  exact (originalOrdinaryTreeArityPath_conditionedBlackSize_integral_limit p f).comp
    (tendsto_add_atTop_nat 1)

end WP.V5.Brownian.BC.OrdinaryOffspring
