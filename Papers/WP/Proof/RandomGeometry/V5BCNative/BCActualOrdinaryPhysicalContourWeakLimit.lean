import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalEndMatch
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalArityScale
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalArityComparison
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourHeightWeakTransfer

/-! The full normalized physical contour inherits the weak limit of
the actual ordinary arity excursion on the original fixed-leaf law. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology ENNReal unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

private abbrev Path := C(I, ℝ)
private abbrev conversion := actualBlackMutantPhysicalLengthMean / actualOrdinaryRightSiblingMean

/-- The conditioned probability measure on the original half-type
angular binary tree of the prescribed positive physical leaf count. -/
def originalHalfTypeFixedLeafProbability (n : ℕ) : ProbabilityMeasure FiniteTree :=
  ⟨ChildLaw.conditionedChild (n + 1), ChildLaw.conditionedChild_probability _ (Nat.succ_pos n)⟩

/-- The radial excursion limit with the original half-type arity-to-height
constant, before evaluating the underlying original angular moments. -/
def originalHalfTypePhysicalContourExcursionProbability : ProbabilityMeasure Path :=
  actualArityRadialExcursionProbability.map (fun f => originalOrdinaryPhysicalArityScale • f)

private def scaledComparisonPath (t : FiniteTree) : Path :=
  originalOrdinaryPhysicalArityScale • originalOrdinaryTreeArityPath t

private theorem continuous_physicalArityScale_path :
    Continuous (fun f : Path => originalOrdinaryPhysicalArityScale • f) :=
  by fun_prop

private theorem measurable_scaledComparisonPath : Measurable scaledComparisonPath :=
  continuous_physicalArityScale_path.measurable.comp measurable_originalOrdinaryTreeArityPath

private def visitGridTime (t : FiniteTree)
    (k : Fin ((ordinaryMarkedWordReadout t).length + 1)) : I :=
  actualMarkedBridgeArityGridTime (Nat.le_of_lt_succ k.isLt)

private def visitGridError (t : FiniteTree) (i : Fin (finiteContourEdgeVisits t).length) (s : I) :
    ℝ :=
  max (dist (physicalVisitEndTime t i) s)
    (dist (finiteNormalizedContourHeight t (physicalVisitEndTime t i)) (scaledComparisonPath t s))

private theorem exists_min_visitGrid (t : FiniteTree) (i : Fin (finiteContourEdgeVisits t).length) :
    ∃ k : Fin ((ordinaryMarkedWordReadout t).length + 1), ∀ l,
      visitGridError t i (visitGridTime t k) ≤ visitGridError t i (visitGridTime t l) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ
    (fun k => visitGridError t i (visitGridTime t k)) ⟨0, Finset.mem_univ _⟩
  exact ⟨k, fun l => hk l (Finset.mem_univ _)⟩

/-- The original arity grid point minimizing the maximum of the clock
error and the normalized height error at this exact physical endpoint. -/
def originalOrdinaryMatchedVisitGridTime (t : FiniteTree)
    (i : Fin (finiteContourEdgeVisits t).length) : I :=
  visitGridTime t (exists_min_visitGrid t i).choose

private theorem originalOrdinaryMatchedVisitGridTime_error_le (t : FiniteTree)
    (i : Fin (finiteContourEdgeVisits t).length) (k : ℕ)
    (hK : k ≤ (ordinaryMarkedWordReadout t).length) :
    visitGridError t i (originalOrdinaryMatchedVisitGridTime t i) ≤
      visitGridError t i (actualMarkedBridgeArityGridTime hK) :=
  (exists_min_visitGrid t i).choose_spec ⟨k, Nat.lt_succ_of_le hK⟩

private theorem ae_originalHalfType_exploration (n : ℕ) :
    ∀ᵐ t ∂ChildLaw.conditionedChild (n + 1),
      ∃ v : OrdinaryExplorationTree, v.val.val = t := by
  have h : ∀ᵐ t ∂ordinaryChildLaw, ∃ v : OrdinaryExplorationTree, v.val.val = t := by
    change ∀ᵐ t ∂criticalTreeMeasure (Real.pi / 2),
      ∃ v : OrdinaryExplorationTree, v.val.val = t
    filter_upwards [SourceConstruction.criticalTreeMeasure_ae_strict (Real.pi / 2),
      criticalOrdinaryHalf_ae_noRightCubicAngles] with t hs hr
    exact ⟨⟨⟨t, hs⟩, hr⟩, rfl⟩
  unfold ChildLaw.conditionedChild
  exact Measure.ae_smul_measure (ae_restrict_of_ae h) _

private theorem ordinaryMatchedVisitGridTime_error_vanishes (p : ProbabilityMeasure Path)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (ChildLaw.conditionedChild (n + 1)).real
      {t | ∃ i, ε ≤ visitGridError t i (originalOrdinaryMatchedVisitGridTime t i)} < η := by
  let δ := ε / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let hShift : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n 1) tendsto_id
  let A (n : ℕ) : Set FiniteTree := {t |
    ∃ (v u : OrdinaryExplorationTree) (j : ℕ) (q : List (List Bool)),
    v.val.val = t ∧ (actualOrdinaryPreorderPortPaths v)[j]? = some q ∧
    treeAfter (decode t.1 t.2) q.flatten = some (decode u.val.val.1 u.val.val.2) ∧
    δ * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ (ordinaryRootPhysicalVisitCount u.val.val : ℝ)}
  let B (n : ℕ) : Set FiniteTree := {t | ∃ v : OrdinaryExplorationTree, v.val.val = t ∧
    ∃ (j : ℕ) (hJ : j < (ordinaryMarkedWordReadout t).length) (q : List (List Bool)),
      (actualOrdinaryPreorderPortPaths v)[j]? = some q ∧
      δ * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ |(q.flatten.length : ℝ) -
        conversion * (Real.sqrt ((ordinaryMarkedWordReadout t).length : ℝ) *
          originalOrdinaryTreeArityPath t (actualMarkedBridgeArityGridTime hJ.le))|}
  let C : Set FiniteTree := {t | ∃ v : OrdinaryExplorationTree, v.val.val = t ∧
    ∃ (j : ℕ) (_ : j < (ordinaryMarkedWordReadout t).length) (q : List (List Bool)),
      (actualOrdinaryPreorderPortPaths v)[j]? = some q ∧
      δ ≤ |actualOrdinaryPhysicalEntryTime t q.flatten -
        (j : ℝ) / (ordinaryMarkedWordReadout t).length|}
  let D : Set FiniteTree := {t |
    ∃ (v u : OrdinaryExplorationTree) (j : ℕ) (q : List (List Bool))
    (before after : List (ℕ × ℕ)), v.val.val = t ∧
    (actualOrdinaryPreorderPortPaths v)[j]? = some q ∧
    treeAfter (decode t.1 t.2) q.flatten = some (decode u.val.val.1 u.val.val.2) ∧
    before.length = j ∧ ordinaryMarkedWordReadout t =
      before ++ ordinaryMarkedWordReadout u.val.val ++ after ∧
    δ ≤ |actualOrdinaryPhysicalExitTime t q.flatten -
      ((j + (ordinaryMarkedWordReadout u.val.val).length : ℕ) : ℝ) /
        (ordinaryMarkedWordReadout t).length|}
  let E (n : ℕ) : Set FiniteTree := {t | δ ≤ dist
    ((conversion * Real.sqrt (((ordinaryMarkedWordReadout t).length : ℝ) /
      (((n + 1 : ℕ) : ℝ) + 1))) • originalOrdinaryTreeArityPath t)
    (scaledComparisonPath t)}
  have hA0 := originalHalfType_fixedLeaf_uniform_patch_visitCount_vanishes p δ hδ
  have hB0 := (originalHalfType_fixedLeaf_uniform_physical_arity_discrepancy_vanishes
    p δ hδ).comp hShift
  have hC0 := (originalHalfType_fixedLeaf_uniform_physical_entry_clock_vanishes
    p δ hδ).comp hShift
  have hD0 := (originalHalfType_fixedLeaf_uniform_physical_exit_clock_vanishes p δ hδ).comp hShift
  have hE0 := originalOrdinaryPhysicalArityScale_error p δ hδ
  have ht : Iio (η / 5) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by positivity)
  have hExtra : ∀ᶠ n : ℕ in atTop,
      (|conversion| + 1) / Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) < δ := by
    have hNat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hShift
    have hS := Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 hNat)
    have hM := (tendsto_inv_atTop_zero.comp hS).const_mul (|conversion| + 1)
    have hM' : Tendsto (fun n : ℕ => (|conversion| + 1) /
        Real.sqrt (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using hM
    exact hM'.eventually (Iio_mem_nhds hδ)
  filter_upwards [hA0.eventually ht, hB0.eventually ht, hC0.eventually ht, hD0.eventually ht,
    hE0.eventually ht, hExtra] with n hAm hBm hCm hDm hEm hExtra
  let ν := ChildLaw.conditionedChild (n + 1)
  let : IsProbabilityMeasure ν := ChildLaw.conditionedChild_probability _ (Nat.succ_pos n)
  let N := n + 1
  let F : Set FiniteTree :=
    {t | ∃ i, ε ≤ visitGridError t i (originalOrdinaryMatchedVisitGridTime t i)}
  have hLeaf : ∀ᵐ t ∂ν, t.1.numLeaves = N := by
    unfold ν ChildLaw.conditionedChild
    exact Measure.ae_smul_measure (ae_restrict_mem (ChildLaw.measurableSet_childSize N)) _
  have hCover : F ≤ᵐ[ν] A n ∪ (B n ∪ (C ∪ (D ∪ E n))) := by
    filter_upwards [hLeaf, ae_originalHalfType_exploration n] with t hLeaf hNative hF
    obtain ⟨v, rfl⟩ := hNative
    obtain ⟨i, hBad⟩ := hF
    by_contra hOutside
    simp only [mem_union, not_or] at hOutside
    rcases hOutside with ⟨hNoA, hNoB, hNoC, hNoD, hNoE⟩
    let w := ordinaryMarkedWordReadout v.val.val
    let R := δ * Real.sqrt (N : ℝ)
    have hPatch (u : OrdinaryExplorationTree) (q : List (List Bool))
        (hq : q ∈ actualOrdinaryPreorderPortPaths v)
        (hu : treeAfter (decode v.val.val.1 v.val.val.2) q.flatten =
          some (decode u.val.val.1 u.val.val.2)) :
        (ordinaryRootPhysicalVisitCount u.val.val : ℝ) ≤ R := by
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
      exact le_of_lt (lt_of_not_ge fun h => hNoA ⟨v, u, j, q, rfl, hj, hu, h⟩)
    have hHeight (j : ℕ) (hj : j < w.length) (q : List (List Bool))
        (hq : (actualOrdinaryPreorderPortPaths v)[j]? = some q) :
        |(q.flatten.length : ℝ) - conversion * (Real.sqrt (w.length : ℝ) *
          originalOrdinaryTreeArityPath v.val.val (actualMarkedBridgeArityGridTime hj.le))| ≤ R :=
      le_of_lt (lt_of_not_ge fun h => hNoB ⟨v, rfl, j, hj, q, hq, h⟩)
    have hEntry (j : ℕ) (hj : j < w.length) (q : List (List Bool))
        (hq : (actualOrdinaryPreorderPortPaths v)[j]? = some q) :
        |actualOrdinaryPhysicalEntryTime v.val.val q.flatten -
          (actualMarkedBridgeArityGridTime hj.le : ℝ)| ≤ δ :=
      le_of_lt (lt_of_not_ge fun h => hNoC ⟨v, rfl, j, hj, q, hq, h⟩)
    have hExit (j : ℕ) (q : List (List Bool)) (u : OrdinaryExplorationTree)
        (before after : List (ℕ × ℕ)) (hq : (actualOrdinaryPreorderPortPaths v)[j]? = some q)
        (hu : treeAfter (decode v.val.val.1 v.val.val.2) q.flatten =
          some (decode u.val.val.1 u.val.val.2)) (hb : before.length = j)
        (hw : w = before ++ ordinaryMarkedWordReadout u.val.val ++ after) :
        |actualOrdinaryPhysicalExitTime v.val.val q.flatten -
          ((j + (ordinaryMarkedWordReadout u.val.val).length : ℕ) : ℝ) / w.length| ≤ δ :=
      le_of_lt (lt_of_not_ge fun h => hNoD ⟨v, u, j, q, before, after, rfl, hq, hu, hb, hw, h⟩)
    obtain ⟨k, hK, hTime, hRaw⟩ :=
      actualOrdinaryPhysicalVisit_end_has_arity_grid v i R R δ hPatch hEntry hExit hHeight
    let s := actualMarkedBridgeArityGridTime hK
    have hScale : dist (originalOrdinaryVisitScaledArityPath v.val.val)
        (scaledComparisonPath v.val.val) < δ := by
      change ¬ δ ≤ dist _ _ at hNoE
      apply lt_of_not_ge
      intro hb
      apply hNoE
      rwa [originalOrdinaryVisitScaledArityPath, hLeaf,
        ← Real.sqrt_div (Nat.cast_nonneg (α := ℝ) w.length)] at hb
    have hEval := (ContinuousMap.dist_le hδ.le).mp hScale.le s
    have hSize : N ≤ (finiteContourEdgeVisits v.val.val).length := by
      rw [finiteContourEdgeVisits_length, hLeaf]
      dsimp [N]
      omega
    have hNR : (1 : ℝ) ≤ N := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hD : 0 < ((finiteContourEdgeVisits v.val.val).length : ℝ) :=
      Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
    have hSqrtOne : 1 ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hNR
    have hSqrt : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      nlinarith only [Real.sq_sqrt (show 0 ≤ (N : ℝ) by positivity), hSqrtOne]
    have hClock : dist (physicalVisitEndTime v.val.val i) s ≤ 2 * δ := by
      refine hTime.trans ?_
      have hR : R / (finiteContourEdgeVisits v.val.val).length ≤ δ := by
        apply (div_le_iff₀ hD).mpr
        exact mul_le_mul_of_nonneg_left (hSqrt.trans (Nat.cast_le.mpr hSize)) hδ.le
      linarith only [hR]
    have hDen : 0 < Real.sqrt ((N : ℝ) + 1) := by positivity
    have hBnd : R / Real.sqrt ((N : ℝ) + 1) ≤ δ := by
      apply (div_le_iff₀ hDen).mpr
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hδ.le
    have hRaw' : dist (finiteNormalizedContourHeight v.val.val (physicalVisitEndTime v.val.val i))
        (originalOrdinaryVisitScaledArityPath v.val.val s) ≤ 3 * δ := by
      rw [hLeaf] at hRaw
      refine hRaw.trans ?_
      change (R + R + |conversion| + 1) / Real.sqrt ((N : ℝ) + 1) ≤ _
      rw [show R + R + |conversion| + 1 = (R + R) + (|conversion| + 1) by ring,
        add_div, add_div]
      exact (add_le_add (add_le_add hBnd hBnd) hExtra.le).trans_eq (by ring)
    have hFix := (dist_triangle _ _ _).trans (add_le_add hRaw' hEval)
    have hChoose := originalOrdinaryMatchedVisitGridTime_error_le v.val.val i k hK
    have hBound : visitGridError v.val.val i s ≤ 4 * δ := by
      apply max_le
      · exact hClock.trans (by linarith only [hδ])
      · exact hFix.trans_eq (by ring)
    have hε' : 4 * δ < ε := by dsimp [δ]; linarith only [hε]
    exact (not_le_of_gt ((hChoose.trans hBound).trans_lt hε')) hBad
  have hMass : ν.real F ≤ ν.real (A n ∪ (B n ∪ (C ∪ (D ∪ E n)))) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hCover)
  have hSumA := measureReal_union_le (μ := ν) (A n) (B n ∪ (C ∪ (D ∪ E n)))
  have hSumB := measureReal_union_le (μ := ν) (B n) (C ∪ (D ∪ E n))
  have hSumC := measureReal_union_le (μ := ν) C (D ∪ E n)
  have hSumD := measureReal_union_le (μ := ν) D (E n)
  change ν.real F < η
  change ν.real (A n) < η / 5 at hAm
  change ν.real (B n) < η / 5 at hBm
  change ν.real C < η / 5 at hCm
  change ν.real D < η / 5 at hDm
  change ν.real (E n) < η / 5 at hEm
  linarith only [hMass, hSumA, hSumB, hSumC, hSumD, hAm, hBm, hCm, hDm, hEm]

/-- The complete original half-type physical contour lifetime converges
weakly to the true scaled radial excursion, with the scale expressed
using the original angular branch means and original red proportion. -/
theorem originalHalfTypePhysicalContourHeight_weak_limit (p : ProbabilityMeasure Path) :
    Tendsto (fun n : ℕ =>
      (originalHalfTypeFixedLeafProbability n).map finiteNormalizedContourHeight)
      atTop (𝓝 originalHalfTypePhysicalContourExcursionProbability) := by
  let μ := originalHalfTypeFixedLeafProbability
  let size (n : ℕ) := n + 1
  let A (_ : ℕ) := scaledComparisonPath
  let Q := originalHalfTypePhysicalContourExcursionProbability
  let grid (_ : ℕ) := originalOrdinaryMatchedVisitGridTime
  have hSize : Tendsto size atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n 1) tendsto_id
  have hExact (n : ℕ) : ∀ᵐ t ∂(μ n).toMeasure, t.1.numLeaves = size n := by
    change ∀ᵐ t ∂ChildLaw.conditionedChild (n + 1), t.1.numLeaves = n + 1
    unfold ChildLaw.conditionedChild
    exact Measure.ae_smul_measure (ae_restrict_mem (ChildLaw.measurableSet_childSize (n + 1))) _
  have hMeas (n : ℕ) : AEMeasurable (A n) (μ n).toMeasure :=
    measurable_scaledComparisonPath.aemeasurable
  have hWeak : Tendsto (fun n => (μ n).map (A n)) atTop (𝓝 Q) := by
    have hc := ProbabilityMeasure.continuous_map continuous_physicalArityScale_path
    have hMap := hc.continuousAt.tendsto.comp (originalOrdinaryLeafConditionedArity_weak_limit p)
    apply hMap.congr'
    filter_upwards with n
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_map]
    change ((ChildLaw.conditionedChild (n + 1)).map originalOrdinaryTreeArityPath).map
      (fun f : Path => originalOrdinaryPhysicalArityScale • f) = _
    exact Measure.map_map continuous_physicalArityScale_path.measurable
      measurable_originalOrdinaryTreeArityPath
  apply finiteNormalizedContourHeight_weak_of_physicalVisitEnd
    μ size hSize hExact A hMeas Q hWeak grid
  · intro ε η hε hη
    filter_upwards [ordinaryMatchedVisitGridTime_error_vanishes p ε η hε hη] with n hn
    apply lt_of_le_of_lt _ hn
    apply measureReal_mono
    · intro t ht
      obtain ⟨i, hi⟩ := ht
      exact ⟨i, hi.trans (le_max_right _ _)⟩
    · exact measure_ne_top (μ n).toMeasure _
  · intro ε η hε hη
    filter_upwards [ordinaryMatchedVisitGridTime_error_vanishes p ε η hε hη] with n hn
    apply lt_of_le_of_lt _ hn
    apply measureReal_mono
    · intro t ht
      obtain ⟨i, hi⟩ := ht
      exact ⟨i, hi.trans (le_max_left _ _)⟩
    · exact measure_ne_top (μ n).toMeasure _

end WP.V5.Brownian.BC.OrdinaryOffspring
