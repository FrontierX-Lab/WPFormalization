import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalArityComparison
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityConditionedLimit
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The actual conditioned arity path can be rescaled by the limiting
physical/ordinary size ratio. This preserves the true conditional probability. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology ENNReal unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common WP.V5.Brownian.BC.Geometry

private abbrev Path := C(I, ℝ)
private abbrev conversion := actualBlackMutantPhysicalLengthMean / actualOrdinaryRightSiblingMean

/-- The fixed height scaling relative to the original arity path. -/
def originalOrdinaryPhysicalArityScale : ℝ := conversion / Real.sqrt actualBCMarkedRedMean

/-- Tightness of the actual arity path in the sup norm on its original fixed-leaf law. -/
theorem originalOrdinaryArityPath_norm_tail (p : ProbabilityMeasure Path) (η : ℝ) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, (ChildLaw.conditionedChild (n + 1)).real
      {t | B ≤ ‖originalOrdinaryTreeArityPath t‖} < η := by
  let Q := actualArityRadialExcursionProbability
  obtain ⟨K, hK, hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := Q.toMeasure)) (ENNReal.ofReal (η / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hη))
  have hQ := hTail Q.toMeasure (by simp)
  obtain ⟨M, hM⟩ := (hK.image continuous_norm).bddAbove
  let B := |M| + 1
  have hB : 0 < B := by positivity
  let E : Set Path := {f | B ≤ ‖f‖}
  have hEC : E ⊆ Kᶜ := by
    intro f hf hk
    have hBound := hM ⟨f, hk, rfl⟩
    have hBF : B ≤ ‖f‖ := hf
    dsimp [B] at hBF
    linarith [le_abs_self M]
  refine ⟨B, hB, ?_⟩
  let P (n : ℕ) := originalOrdinaryLeafConditionedArity (n + 1) (Nat.succ_pos n)
  have hP : Tendsto P atTop (𝓝 Q) := originalOrdinaryLeafConditionedArity_weak_limit p
  have hE : IsClosed E := isClosed_le continuous_const continuous_norm
  have hSmall : ∀ᶠ n : ℕ in atTop, (P n).toMeasure E < ENNReal.ofReal η := by
    refine eventually_lt_of_limsup_lt ?_ ?_
    · calc
        _ ≤ Q.toMeasure E := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP hE
        _ ≤ ENNReal.ofReal (η / 2) := (measure_mono hEC).trans hQ
        _ < ENNReal.ofReal η := ENNReal.ofReal_lt_ofReal_iff hη |>.mpr (half_lt_self hη)
    · exact ⟨1, eventually_map.mpr (Eventually.of_forall fun _ => prob_le_one)⟩
  filter_upwards [hSmall] with n hn
  change ((ChildLaw.conditionedChild (n + 1)) (originalOrdinaryTreeArityPath ⁻¹' E)).toReal < η
  rw [← Measure.map_apply measurable_originalOrdinaryTreeArityPath hE.measurableSet,
    ← ENNReal.toReal_ofReal hη.le]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top (P n).toMeasure _)
    ENNReal.ofReal_ne_top).mpr hn

private theorem ordinary_arity_scale_at_fixed_size (n : ℕ) (t : FiniteTree)
    (hSize : t.1.numLeaves = n) (hn : 0 < n) :
    conversion * Real.sqrt (((ordinaryMarkedWordReadout t).length : ℝ) / ((n : ℝ) + 1)) =
      conversion * Real.sqrt (((n : ℝ) / ((n : ℝ) + 1)) /
        originalOrdinaryMarkedLeafProportion t) := by
  by_cases h : (ordinaryMarkedWordReadout t).length = 0
  · simp [originalOrdinaryMarkedLeafProportion, h]
  have h' : ((ordinaryMarkedWordReadout t).length : ℝ) ≠ 0 := by exact_mod_cast h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  congr 2
  unfold originalOrdinaryMarkedLeafProportion
  rw [hSize]
  field_simp

/-- Under the original fixed-leaf laws, using the actual random size
ratio or its limiting value gives the same uniformly close physical proxies. -/
theorem originalOrdinaryPhysicalArityScale_error
    (p : ProbabilityMeasure Path) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (ChildLaw.conditionedChild (n + 1)).real {t |
      ε ≤ dist
        ((conversion * Real.sqrt (((ordinaryMarkedWordReadout t).length : ℝ) /
          (((n + 1 : ℕ) : ℝ) + 1))) • originalOrdinaryTreeArityPath t)
        (originalOrdinaryPhysicalArityScale • originalOrdinaryTreeArityPath t)}) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let r := actualBCMarkedRedMean
  have hr : 0 < r := actualBCMarkedRedMean_mem_unit.1
  let f (z : ℝ × ℝ) : ℝ := conversion * Real.sqrt (z.1 / z.2)
  have hf : ContinuousAt f (1, r) :=
    continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
      (continuous_fst.continuousAt.div continuous_snd.continuousAt hr.ne'))
  obtain ⟨B, hB, hNorm⟩ := originalOrdinaryArityPath_norm_tail p (η / 3) (by positivity)
  have hεB : 0 < ε / (B + 1) := by positivity
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.mp hf (ε / (B + 1)) hεB
  let a (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)
  have hLimA : Tendsto a atTop (𝓝 1) := by
    have hN : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h : Tendsto (fun n : ℕ => (1 : ℝ) - ((((n + 1 : ℕ) : ℝ) + 1))⁻¹) atTop (𝓝 (1 - 0)) :=
      hOne.sub (tendsto_inv_atTop_zero.comp hN)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [] with n
    dsimp [a]
    field_simp
    ring
  have hProp := (originalOrdinaryMarked_leafProportion_conditioned δ hδ).comp
    (tendsto_add_atTop_nat 1)
  filter_upwards [hNorm, (tendsto_order.mp hProp).2 (η / 3) (by positivity),
    (Metric.tendsto_nhds.mp hLimA) δ hδ] with n hN hP hTime
  let ν := ChildLaw.conditionedChild (n + 1)
  let _ : IsProbabilityMeasure ν := ChildLaw.conditionedChild_probability (n + 1) (Nat.succ_pos n)
  let A : Set FiniteTree := {t | B ≤ ‖originalOrdinaryTreeArityPath t‖}
  let C : Set FiniteTree := {t | δ ≤ |originalOrdinaryMarkedLeafProportion t - r|}
  have hLeaf : ∀ᵐ t ∂ν, t.1.numLeaves = n + 1 := by
    unfold ν ChildLaw.conditionedChild
    exact Measure.ae_smul_measure (ae_restrict_mem (ChildLaw.measurableSet_childSize (n + 1))) _
  have hCover : {t | ε ≤ dist
      ((conversion * Real.sqrt (((ordinaryMarkedWordReadout t).length : ℝ) /
        (((n + 1 : ℕ) : ℝ) + 1))) • originalOrdinaryTreeArityPath t)
      (originalOrdinaryPhysicalArityScale • originalOrdinaryTreeArityPath t)}
      ≤ᵐ[ν] A ∪ C := by
    filter_upwards [hLeaf] with t ht hBad
    by_contra h
    have hA : ‖originalOrdinaryTreeArityPath t‖ < B := lt_of_not_ge (fun h' => h (Or.inl h'))
    have hC : dist (originalOrdinaryMarkedLeafProportion t) r < δ := by
      rw [Real.dist_eq]
      exact lt_of_not_ge (fun h' => h (Or.inr h'))
    have hClock : dist (a n, originalOrdinaryMarkedLeafProportion t) (1, r) < δ := by
      rw [Prod.dist_eq]
      exact max_lt hTime hC
    have hStep := hfδ hClock
    rw [Real.dist_eq] at hStep
    have hF : f (1, r) = originalOrdinaryPhysicalArityScale := by
      dsimp [f, originalOrdinaryPhysicalArityScale]
      rw [one_div, Real.sqrt_inv, div_eq_mul_inv]
    rw [hF] at hStep
    have he := ordinary_arity_scale_at_fixed_size (n + 1) t ht (Nat.succ_pos n)
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, he] at hBad
    change ε ≤ |f (a n, originalOrdinaryMarkedLeafProportion t) -
      originalOrdinaryPhysicalArityScale| *
      ‖originalOrdinaryTreeArityPath t‖ at hBad
    have hProd := mul_le_mul hStep.le hA.le (norm_nonneg _) hεB.le
    have hFrac : (ε / (B + 1)) * B < ε := by
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith
    exact (not_le_of_gt (hProd.trans_lt hFrac)) hBad
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hm : ν.real _ ≤ ν.real (A ∪ C) :=
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hCover)
  have huv := measureReal_union_le (μ := ν) A C
  change ν.real A < η / 3 at hN
  change ν.real C < η / 3 at hP
  exact hm.trans_lt (huv.trans_lt (by linarith))

end WP.V5.Brownian.BC.OrdinaryOffspring
