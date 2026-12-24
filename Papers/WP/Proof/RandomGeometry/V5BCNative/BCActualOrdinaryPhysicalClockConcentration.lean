import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalLeafPrefix
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRedPrefixConcentration
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryUniformHeightErrors

/-! The native ordinary traversal times and the actual binary contour
entry times are uniformly close under the original fixed-leaf law. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

private abbrev Path := C(Icc (0 : ℝ) 1, ℝ)

/-- The genuine physical time attained on finishing the descending visit
through a component root address in the original finite binary tree. -/
def actualOrdinaryPhysicalEntryTime (t : FiniteTree) (address : List Bool) : ℝ :=
  ((contourEntryIndex (decode t.1 t.2) address : ℝ) + 1) / (finiteContourEdgeVisits t).length

theorem actualOrdinaryPhysicalEntryTime_eq_actual_visit (t : FiniteTree)
    (address : List Bool) (j : Fin (finiteContourEdgeVisits t).length)
    (h : (finiteContourEdgeVisits t).get j = (address, true)) :
    actualOrdinaryPhysicalEntryTime t address =
      ((j.val : ℝ) + 1) / (finiteContourEdgeVisits t).length := by
  have hj := contourEdgeVisits_entryIndex_eq_of_get (decode t.1 t.2) address j h
  rw [actualOrdinaryPhysicalEntryTime, hj]

private theorem depthScale_eventually_small (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C / Real.sqrt (n : ℝ) < ε := by
  have hT : Tendsto (fun n : ℕ => C / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have hS : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hS).const_mul C
  exact hT.eventually (Iio_mem_nhds hε)

/-- Under the genuine fixed-leaf law, the original physical entry time
is uniformly close to the marked ordinary preorder grid time. -/
theorem originalHalfType_fixedLeaf_uniform_physical_entry_clock_vanishes
    (p : ProbabilityMeasure Path) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (ChildLaw.conditionedChild n).real
      {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
        ∃ (i : ℕ) (_ : i < (ordinaryMarkedWordReadout t).length) (q : List (List Bool)),
          (actualOrdinaryPreorderPortPaths u)[i]? = some q ∧
          ε ≤ |actualOrdinaryPhysicalEntryTime t q.flatten -
            (i : ℝ) / (ordinaryMarkedWordReadout t).length|})
      atTop (𝓝 0) := by
  let d := actualBlackMutantPhysicalLengthMean
  let A (n : ℕ) : Set FiniteTree := {t | ∃ i ≤ (ordinaryMarkedWordReadout t).length,
    ε / 2 ≤ |(ordinaryMarkedRedPrefix (ordinaryMarkedWordReadout t) i : ℝ) / n -
      (i : ℝ) / (ordinaryMarkedWordReadout t).length|}
  let B (n : ℕ) : Set FiniteTree := {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
    ∃ q ∈ actualOrdinaryPreorderPortPaths u, Real.sqrt (n : ℝ) ≤
      |(q.flatten.length : ℝ) - d * (q.length : ℝ)|}
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K, hK, hDepth⟩ := originalHalfType_fixedLeaf_ordinaryDepth_tight p (η / 3)
    (by positivity)
  let C := (|d| + 1) * K + 4
  have hA := (originalOrdinaryMarked_redPrefix_ratio_conditioned (ε / 2) (half_pos hε)).eventually
    (gt_mem_nhds (show 0 < η / 3 by positivity))
  have hB := (originalHalfType_fixedLeaf_uniform_physical_height_error_vanishes
    p 1 one_pos).eventually (gt_mem_nhds (show 0 < η / 3 by positivity))
  have hSmall := depthScale_eventually_small C (ε / 2) (half_pos hε)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hDepth, hA, hB, hSmall]
    with n hn hDepth hA hB hSmall
  let ν := ChildLaw.conditionedChild n
  let : IsProbabilityMeasure ν := ChildLaw.conditionedChild_probability n hn
  let E : Set FiniteTree := {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
    ∃ (i : ℕ) (_ : i < (ordinaryMarkedWordReadout t).length) (q : List (List Bool)),
      (actualOrdinaryPreorderPortPaths u)[i]? = some q ∧
      ε ≤ |actualOrdinaryPhysicalEntryTime t q.flatten -
        (i : ℝ) / (ordinaryMarkedWordReadout t).length|}
  let D : Set FiniteTree := {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
    ∃ q ∈ actualOrdinaryRightSiblingPaths u, K * Real.sqrt (n : ℝ) ≤ (q.length : ℝ)}
  have hLeaf : ∀ᵐ t ∂ν, t.1.numLeaves = n := by
    unfold ν ChildLaw.conditionedChild
    exact Measure.ae_smul_measure (ae_restrict_mem (ChildLaw.measurableSet_childSize n)) _
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let m := Real.sqrt (n : ℝ)
  have hm : 0 < m := Real.sqrt_pos.mpr hN
  have hmSq : m^2 = (n : ℝ) := Real.sq_sqrt hN.le
  have hmOne : 1 ≤ m := by
    have hOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [m]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hOne
  have hCover : E ≤ᵐ[ν] A n ∪ (B n ∪ D) := by
    filter_upwards [hLeaf] with t htLeaf ht
    obtain ⟨u, rfl, i, hi, q, hq, hErr⟩ := ht
    by_contra hOutside
    have hNoA : u.val.val ∉ A n := fun h => hOutside (Or.inl h)
    have hNoB : u.val.val ∉ B n := fun h => hOutside (Or.inr (Or.inl h))
    have hNoD : u.val.val ∉ D := fun h => hOutside (Or.inr (Or.inr h))
    have hMem := List.mem_iff_getElem?.mpr ⟨i, hq⟩
    have hDepthMem : q.length ∈ (actualOrdinaryPreorderPortPaths u).map List.length :=
      List.mem_map.mpr ⟨q, hMem, rfl⟩
    rw [actualOrdinaryPreorderPortPaths_map_length,
      ← actualOrdinaryRightSiblingPaths_map_length] at hDepthMem
    obtain ⟨q', hq', hLen⟩ := List.mem_map.mp hDepthMem
    have hDq : (q.length : ℝ) < K * m := by
      apply lt_of_not_ge
      intro hh
      exact hNoD ⟨u, rfl, q', hq', by simpa only [hLen] using hh⟩
    have hPq : |(q.flatten.length : ℝ) - d * (q.length : ℝ)| < m :=
      lt_of_not_ge fun h => hNoB ⟨u, rfl, q, hMem, h⟩
    have hPq' : (q.flatten.length : ℝ) ≤ (|d| * K + 1) * m := by
      have hM := mul_le_mul_of_nonneg_left hDq.le (abs_nonneg d)
      have hC := mul_le_mul_of_nonneg_right (le_abs_self d)
        (Nat.cast_nonneg (α := ℝ) q.length)
      have hF := (le_abs_self ((q.flatten.length : ℝ) - d * (q.length : ℝ))).trans hPq.le
      nlinarith only [hM, hC, hF]
    have hRed : |(ordinaryMarkedRedPrefix (ordinaryMarkedWordReadout u.val.val) i : ℝ) / n -
        (i : ℝ) / (ordinaryMarkedWordReadout u.val.val).length| < ε / 2 :=
      lt_of_not_ge fun h => hNoA ⟨i, hi.le, h⟩
    obtain ⟨q₀, hq₀, _, j, s, hs, hj, _, hTime⟩ :=
      actualOrdinaryMarkedWordReadout_physical_entry_near_red_prefix u i hi
    have hEq := Option.some.inj (hq₀.symm.trans hq)
    subst q₀
    have hClock : (s : ℝ) = actualOrdinaryPhysicalEntryTime u.val.val q.flatten :=
      hs.trans (actualOrdinaryPhysicalEntryTime_eq_actual_visit u.val.val q.flatten j hj).symm
    rw [hClock, htLeaf] at hTime
    let V := (finiteContourEdgeVisits u.val.val).length
    have hV : n ≤ V := by
      change n ≤ (finiteContourEdgeVisits u.val.val).length
      rw [finiteContourEdgeVisits_length, htLeaf]
      omega
    have hSum : ((q.flatten.length : ℝ) + 3) / V + (q.length : ℝ) / n ≤ C / m := by
      calc
        _ ≤ ((q.flatten.length : ℝ) + 3) / n + (q.length : ℝ) / n :=
          add_le_add (div_le_div_of_nonneg_left (by positivity) hN
            (Nat.cast_le.mpr hV)) le_rfl
        _ ≤ (C * m) / n := by
          rw [← add_div]
          apply div_le_div_of_nonneg_right _ hN.le
          dsimp only [C]
          nlinarith only [hPq', hDq.le, hmOne]
        _ = _ := by rw [← hmSq]; field_simp [hm.ne']
    have hTime' := hTime.trans_lt (hSum.trans_lt hSmall)
    have hAll := (abs_sub_le (actualOrdinaryPhysicalEntryTime u.val.val q.flatten)
      ((ordinaryMarkedRedPrefix (ordinaryMarkedWordReadout u.val.val) i : ℝ) / n)
      ((i : ℝ) / (ordinaryMarkedWordReadout u.val.val).length))
    change |actualOrdinaryPhysicalEntryTime u.val.val q.flatten -
      (ordinaryMarkedRedPrefix (ordinaryMarkedWordReadout u.val.val) i : ℝ) / n| < ε / 2
      at hTime'
    change ε ≤ |actualOrdinaryPhysicalEntryTime u.val.val q.flatten -
      (i : ℝ) / (ordinaryMarkedWordReadout u.val.val).length| at hErr
    linarith only [hAll, hTime', hRed, hErr]
  have hMass : ν.real E ≤ ν.real (A n ∪ (B n ∪ D)) :=
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hCover)
  have hUnion := measureReal_union_le (μ := ν) (A n) (B n ∪ D)
  have hUnion' := measureReal_union_le (μ := ν) (B n) D
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  change ν.real E < η
  change ν.real (A n) < η / 3 at hA
  change ν.real {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
    ∃ q ∈ actualOrdinaryPreorderPortPaths u, 1 * Real.sqrt (n : ℝ) ≤
      |(q.flatten.length : ℝ) - d * (q.length : ℝ)|} < η / 3 at hB
  simp only [one_mul] at hB
  change ν.real (B n) < η / 3 at hB
  change ν.real D ≤ η / 3 at hDepth
  linarith only [hMass, hUnion, hUnion', hA, hB, hDepth]

end WP.V5.Brownian.BC.OrdinaryOffspring
