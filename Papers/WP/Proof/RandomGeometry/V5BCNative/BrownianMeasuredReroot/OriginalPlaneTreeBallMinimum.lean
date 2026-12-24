import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBallVertices

/-! The distinguished ball can be bounded in terms of the continuous head
by keeping only the first visit to each original vertex. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped unitInterval
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
open Mark

variable {m : ℕ}

theorem slot_fibre {i : ℕ} (hi : i < 2 * m) :
    MeasurableSet {s : I | (slot m s).val = i} ∧
    (volume : Measure I).real {s : I | (slot m s).val = i} = 1 / (2 * (m : ℝ)) := by
  let D : ℝ := ((2 * m : ℕ) : ℝ)
  have hd : 0 < D := by unfold D; exact_mod_cast (show 0 < 2 * m by omega)
  have hl : (i : ℝ) + 1 ≤ D := by unfold D; exact_mod_cast hi
  let a : I := ⟨i / D, by positivity, (div_le_one hd).mpr (by linarith)⟩
  let b : I := ⟨(i + 1 : ℝ) / D, by positivity, (div_le_one hd).mpr hl⟩
  have hs : {s : I | (slot m s).val = i} = Ico a b := by
    ext s
    change ⌊D * s.val⌋₊ = i ↔ (i : ℝ) / D ≤ s.val ∧ s.val < (i + 1 : ℝ) / D
    rw [Nat.floor_eq_iff (mul_nonneg hd.le s.property.1), div_le_iff₀' hd, lt_div_iff₀' hd]
  rw [hs, measureReal_def, unitInterval.volume_Ico]
  refine ⟨measurableSet_Ico, ?_⟩
  change (ENNReal.ofReal (((i : ℝ) + 1) / D - i / D)).toReal = _
  rw [← sub_div, add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity)]
  simp [D]

variable (hm : 0 < m) (q : PlaneLabelledTree m)
local notation "C" => originalPlaneLabelledTreeContour hm q
local notation "Z" => planeLabelPath hm (scale m) q

private theorem first_below {r : ℝ} {i : Fin (m + 2)} (h₀ : i ≠ 0)
    (hi : i ∈ ballSet hm q none r) {t : I} (ht : (slot m t).val = pointIndexClock q i) :
    (Z) t + pathNegativeMinimum (Z) < r := by
  have h := (Finset.mem_filter.mp hi).2
  rw [pointDist_comm] at h
  have hz := (abs_le.mp (slot_label_error hm q t)).2
  rw [ht] at hz
  rw [planeLabelPath_minimum hm _ _ (scale_pos m).le, finiteNegativeMinimum, Int.cast_neg]
  cases i using Fin.cases with
  | zero => exact (h₀ rfl).elim
  | succ k =>
    rw [pointIndexEquiv_succ, pointDist] at h
    have he : (((C).contour.successorGraph.dist
        (some (firstVertex hm q k)) none : ℕ) : ℝ) =
        ((C).contour.label (firstVertex hm q k) : ℝ) - (C).contour.minimum + 1 := by
      exact_mod_cast (C).contour.successorGraph_dist_point (firstVertex hm q k)
    rw [he] at h
    change (Z) t - scale m * (C).contour.label (firstVertex hm q k) ≤ scale m at hz
    linarith only [hz, h]

theorem ballCount_minimum (r : ℝ) :
    (ballCount hm q none r : ℝ) ≤ 1 + 2 * m * lowTime r (Z) := by
  let S := (ballSet hm q none r).erase 0
  let A (i : Fin (m + 2)) := {s : I | (slot m s).val = pointIndexClock q i}
  have hd : Set.PairwiseDisjoint (↑S) A := by
    intro i hi j hj he
    apply disjoint_left.mpr
    intro t ht ht'
    have hi' := (Finset.mem_erase.mp hi).1
    have hj' := (Finset.mem_erase.mp hj).1
    have h : pointIndexClock q i = pointIndexClock q j :=
      (show (slot m t).val = _ from ht).symm.trans ht'
    apply he
    cases i using Fin.cases with
    | zero => exact (hi' rfl).elim
    | succ k =>
      cases j using Fin.cases with
      | zero => exact (hj' rfl).elim
      | succ l => exact congrArg Fin.succ (firstVertexClock_injective q h)
  have hu : (⋃ i ∈ S, A i) ⊆ {s : I | (Z) s + pathNegativeMinimum (Z) < r} := by
    refine iUnion₂_subset fun i hi t ht => ?_
    obtain ⟨h₀, hi'⟩ := Finset.mem_erase.mp hi
    exact first_below hm q h₀ hi' ht
  have he (i : Fin (m + 2)) := slot_fibre (pointIndexClock_lt hm q i)
  have hv : (S.card : ℝ) / (2 * m) ≤ lowTime r (Z) := by
    refine le_trans ?_ (measureReal_mono hu)
    rw [measureReal_biUnion_finset hd (fun i _ => (he i).1)]
    have ha (i : Fin (m + 2)) : (volume : Measure I).real (A i) = 1 / (2 * m) := (he i).2
    simp_rw [ha]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  have hc : (ballCount hm q none r : ℝ) ≤ S.card + 1 := by
    have h : ballCount hm q none r - 1 ≤ S.card := Finset.pred_card_le_card_erase
    exact_mod_cast (show ballCount hm q none r ≤ S.card + 1 by omega)
  linarith only [hc, (div_le_iff₀' (by positivity)).mp hv]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
