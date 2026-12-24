import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityConditionedLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingDepthControl
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingFixedSize
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingMean
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! The actual maximum ordinary depth is tight at the square-root scale
under the original fixed-leaf law. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

private abbrev Path := C(Icc (0 : ℝ) 1, ℝ)

private theorem fixedLeafArityNorm_tight (p : ProbabilityMeasure Path) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n : ℕ in atTop, (ChildLaw.conditionedChild n).real
      {t | R < ‖originalOrdinaryTreeArityPath t‖} ≤ ε := by
  let law (n : ℕ) := originalOrdinaryLeafConditionedArity (n + 1) (Nat.succ_pos n)
  let S := insert actualArityRadialExcursionProbability (range law)
  have hWeak : Tendsto law atTop (𝓝 actualArityRadialExcursionProbability) :=
    originalOrdinaryLeafConditionedArity_weak_limit p
  have hTight := isTightMeasureSet_of_isCompact_closure hWeak.isCompact_insert_range.closure
  obtain ⟨C, hC, hSmall⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight
      (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨R, hR⟩ := (hC.image continuous_norm).bddAbove
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  have hSubset : {x : Path | max R 0 < ‖x‖} ⊆ Cᶜ := by
    intro x hx hxC
    exact (not_le_of_gt hx) ((hR (mem_image_of_mem _ hxC)).trans (le_max_left _ _))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hSmall' := hSmall (law m : Measure Path)
    ⟨law m, mem_insert_of_mem _ (mem_range_self m), rfl⟩
  have hMap : (law m : Measure Path) {x | max R 0 < ‖x‖} =
      (ChildLaw.conditionedChild (m + 1)) {t | max R 0 < ‖originalOrdinaryTreeArityPath t‖} := by
    change ((ChildLaw.conditionedChild (m + 1)).map originalOrdinaryTreeArityPath) _ = _
    exact Measure.map_apply measurable_originalOrdinaryTreeArityPath
      (measurableSet_lt measurable_const continuous_norm.measurable)
  rw [measureReal_def, ← hMap]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono hSubset).trans hSmall')).trans_eq (ENNReal.toReal_ofReal hε.le)

private theorem proportionBad_of_length_large (t : FiniteTree) :
    2 / actualBCMarkedRedMean * (t.1.numLeaves : ℝ) <
      ((ordinaryMarkedWordReadout t).length : ℝ) →
      actualBCMarkedRedMean / 2 ≤
        |originalOrdinaryMarkedLeafProportion t - actualBCMarkedRedMean| := by
  intro hLong
  let μ := actualBCMarkedRedMean
  have hμ : 0 < μ := actualBCMarkedRedMean_mem_unit.1
  have hN : 0 < ((ordinaryMarkedWordReadout t).length : ℝ) :=
    lt_of_le_of_lt (by positivity) hLong
  have hmul := mul_lt_mul_of_pos_left hLong hμ
  change μ * ((2 / μ) * (t.1.numLeaves : ℝ)) <
    μ * ((ordinaryMarkedWordReadout t).length : ℝ) at hmul
  rw [show μ * ((2 / μ) * (t.1.numLeaves : ℝ)) = 2 * (t.1.numLeaves : ℝ) by
    field_simp [hμ.ne']] at hmul
  have hRatio : originalOrdinaryMarkedLeafProportion t < μ / 2 := by
    unfold originalOrdinaryMarkedLeafProportion
    apply (div_lt_iff₀ hN).2
    linarith
  exact (show μ / 2 ≤ -(originalOrdinaryMarkedLeafProportion t - μ) by linarith).trans
    (neg_le_abs _)

/-- For each probability tolerance, the depth of every actual ordinary
vertex is bounded by a fixed multiple of the square root of the original
leaf count, except on a set of eventually smaller probability. -/
theorem originalHalfType_fixedLeaf_ordinaryDepth_tight (p : ProbabilityMeasure Path)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (ChildLaw.conditionedChild n).real
      {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
        ∃ q ∈ actualOrdinaryRightSiblingPaths u,
          K * Real.sqrt (n : ℝ) ≤ (q.length : ℝ)} ≤ ε := by
  obtain ⟨R, hR, hNorm⟩ := fixedLeafArityNorm_tight p (ε / 3) (by positivity)
  let μ := actualBCMarkedRedMean
  let L := 2 / μ
  let c := actualOrdinaryRightSiblingMean
  have hμ : 0 < μ := actualBCMarkedRedMean_mem_unit.1
  have hL : 0 < L := by dsimp [L]; positivity
  have hc : 0 < c := actualOrdinaryRightSiblingMean_pos
  let K := (R * Real.sqrt L + 2) / c
  have hK : 0 < K := by dsimp [K]; positivity
  let H (n : ℕ) := ⌈K * Real.sqrt (n : ℝ)⌉₊
  refine ⟨K, hK, ?_⟩
  have hH : ∀ᶠ n : ℕ in atTop, (H n : ℝ) ≤ (K + 1) * Real.sqrt (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hSqrt : 1 ≤ Real.sqrt (n : ℝ) := by
      have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simpa using Real.sqrt_le_sqrt h
    have h := Nat.ceil_lt_add_one (show 0 ≤ K * Real.sqrt (n : ℝ) by positivity)
    change (H n : ℝ) < K * Real.sqrt (n : ℝ) + 1 at h
    nlinarith
  have hErrorLim := originalHalfType_fixedSize_rightSiblingErrorBelow_vanishes
    (K + 1) 1 (by positivity) one_pos H hH
  have hError := hErrorLim.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))
  have hRatio := (originalOrdinaryMarked_leafProportion_conditioned
    (μ / 2) (half_pos hμ)).eventually
    (gt_mem_nhds (show 0 < ε / 3 by positivity))
  filter_upwards [eventually_gt_atTop (0 : ℕ), hNorm, hError, hRatio]
    with n hn hNorm hError hRatio
  let ν := ChildLaw.conditionedChild n
  let _ := ChildLaw.conditionedChild_probability n hn
  let m := Real.sqrt (n : ℝ)
  have hm : 0 < m := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  let E : Set FiniteTree := actualOrdinaryRightSiblingErrorBelow (H n) m
  let P : Set FiniteTree := {t | μ / 2 ≤ |originalOrdinaryMarkedLeafProportion t - μ|}
  let B : Set FiniteTree := {t | R < ‖originalOrdinaryTreeArityPath t‖}
  let D : Set FiniteTree := {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
    ∃ q ∈ actualOrdinaryRightSiblingPaths u, K * m ≤ (q.length : ℝ)}
  have hLeaf : ∀ᵐ t ∂ν, t.1.numLeaves = n := by
    unfold ν ChildLaw.conditionedChild
    exact Measure.ae_smul_measure (ae_restrict_mem (ChildLaw.measurableSet_childSize n)) _
  have hCover : D ≤ᵐ[ν] E ∪ (P ∪ B) := by
    filter_upwards [hLeaf] with t htLeaf ht
    obtain ⟨u, rfl, q, hq, hDepth⟩ := ht
    by_contra! hfail
    have hNoE : u.val.val ∉ E := fun hu => hfail (Or.inl hu)
    have hNoP : u.val.val ∉ P := fun hu => hfail (Or.inr (Or.inl hu))
    have hNoB : ‖originalOrdinaryTreeArityPath u.val.val‖ ≤ R :=
      le_of_not_gt (fun hu => hfail (Or.inr (Or.inr hu)))
    have hLength : ((ordinaryMarkedWordReadout u.val.val).length : ℝ) ≤ L * (n : ℝ) := by
      apply le_of_not_gt
      change _ < _ → False
      rw [← htLeaf]
      exact fun hz => hNoP (proportionBad_of_length_large u.val.val hz)
    have hAt : H n ≤ q.length := Nat.ceil_le.2 hDepth
    have hBound := actualOrdinaryRightSiblingDepth_le_arityNorm u q hq (H n) hAt m hNoE
    have hArity : Real.sqrt ((ordinaryMarkedWordReadout u.val.val).length : ℝ) *
        ‖originalOrdinaryTreeArityPath u.val.val‖ ≤ R * Real.sqrt L * m := by
      calc
        _ ≤ Real.sqrt (L * (n : ℝ)) * R :=
          mul_le_mul (Real.sqrt_le_sqrt hLength) hNoB (norm_nonneg _) (by positivity)
        _ = _ := by rw [Real.sqrt_mul hL.le]; dsimp [m]; ring
    have hcK : c * K = R * Real.sqrt L + 2 := by dsimp [K]; field_simp [hc.ne']
    have hLow : (R * Real.sqrt L + 2) * m ≤ c * (H n : ℝ) := by
      rw [← hcK, mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil (K * m)) hc.le
    change c * (H n : ℝ) - m ≤ _ at hBound
    linarith
  change ν.real D ≤ ε
  have hE : ν.real E < ε / 3 := by
    change (ChildLaw.conditionedChild n).real E < ε / 3
    rw [ChildLaw.conditionedChild_eq_fixedSize n hn]
    simpa only [one_mul] using hError
  have hP : ν.real P < ε / 3 := hRatio
  have hB : ν.real B ≤ ε / 3 := hNorm
  calc
    _ ≤ ν.real (E ∪ (P ∪ B)) :=
      ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hCover)
    _ ≤ ν.real E + ν.real (P ∪ B) := measureReal_union_le _ _
    _ ≤ ν.real E + (ν.real P + ν.real B) := add_le_add le_rfl (measureReal_union_le _ _)
    _ ≤ _ := by linarith

end WP.V5.Brownian.BC.OrdinaryOffspring
