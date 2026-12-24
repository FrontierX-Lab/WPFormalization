import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFirstVertexClock
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourUniformDistanceLaw
import Mathlib.Logic.Equiv.Fin.Basic

/-! Number the additional point by zero and all other vertices by their
first visits. This expresses the scalar distance law on fixed finite clocks. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open scoped ENNReal

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)

local notation "C" => originalPlaneLabelledTreeContour hm q
local notation "W" => Subtype.val (Prod.fst q)

/-- Uniform vertex rank including the extra vertex. -/
def pointIndexEquiv : Fin (m + 2) ≃ PlaneTreePoint q :=
  (finSuccEquiv (m + 1)).trans (Equiv.optionCongr (firstVertexEquiv hm q))

@[simp] theorem pointIndexEquiv_zero : pointIndexEquiv hm q 0 = none := by
  rw [pointIndexEquiv, Equiv.trans_apply, finSuccEquiv_zero]
  rfl

@[simp] theorem pointIndexEquiv_succ (k : Fin (m + 1)) :
    pointIndexEquiv hm q k.succ = some (firstVertex hm q k) := by
  rw [pointIndexEquiv, Equiv.trans_apply, finSuccEquiv_succ]
  rfl

def pointIndexClock : Fin (m + 2) → ℕ := Fin.cases 0 (firstVertexClock q)

@[simp] theorem pointIndexClock_zero : pointIndexClock q 0 = 0 := rfl

@[simp] theorem pointIndexClock_succ (k : Fin (m + 1)) :
    pointIndexClock q k.succ = firstVertexClock q k := by
  rw [pointIndexClock, Fin.cases_succ]

include hm in
theorem pointIndexClock_lt (i : Fin (m + 2)) : pointIndexClock q i < 2 * m := by
  cases i using Fin.cases with
  | zero => rw [pointIndexClock_zero]; omega
  | succ k => rw [pointIndexClock_succ]; exact firstVertexClock_lt hm q k

private theorem clock_shift {n i h k : ℝ} (hn : 0 < n) (hh : 0 ≤ h)
    (hk : 0 ≤ k) (hk' : k ≤ n) (he : i + h = 2 * k) :
    |i / (2 * n) - (k + 1) / (n + 2)| ≤ h / (2 * n) + 1 / (n + 2) := by
  have hAlg : i / (2 * n) - (k + 1) / (n + 2) =
      (2 * k - n) / (n * (n + 2)) - h / (2 * n) := by
    rw [show i = 2 * k - h by linarith]
    field_simp
    ring
  have hA : |(2 * k - n) / (n * (n + 2))| ≤ 1 / (n + 2) := by
    rw [abs_div, abs_of_pos (show 0 < n * (n + 2) by positivity)]
    have hB : |2 * k - n| ≤ n := abs_le.mpr ⟨by linarith, by linarith⟩
    field_simp
    exact hB
  rw [hAlg]
  have hH : 0 ≤ h / (2 * n) := by positivity
  obtain ⟨hl, hu⟩ := abs_le.mp hA
  exact abs_le.mpr ⟨by linarith, by linarith⟩

include hm in
/-- The error in the traversal time includes exactly one grid interval,
even though the rank counts the additional vertex at zero. -/
theorem pointIndexClock_error (i : Fin (m + 2)) :
    |(pointIndexClock q i : ℝ) / (2 * m) - (i.val : ℝ) / (m + 2)| ≤
      (planeDyckPrefixHeight (W) (pointIndexClock q i) : ℝ) / (2 * m) + 1 / (m + 2) := by
  cases i using Fin.cases with
  | zero =>
    simp only [pointIndexClock_zero, Nat.cast_zero, Fin.val_zero, zero_div, sub_zero, abs_zero]
    positivity
  | succ k =>
    let r := finCongr (congrArg Nat.succ q.1.property.symm) k
    have h := planeDyckPrefixRank_eq (W) _ (planeDyck_firstVisitIndex_le_length (W) r)
    rw [planeDyck_firstVisitIndex_count] at h
    change firstVertexClock q k + planeDyckPrefixHeight (W) (firstVertexClock q k) =
      2 * k.val at h
    rw [pointIndexClock_succ, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    apply clock_shift (by exact_mod_cast hm) (by positivity) (by positivity)
    · exact_mod_cast Nat.le_of_lt_succ k.isLt
    · exact_mod_cast h

/-- The original zero-corner distance expressed at a fixed finite vertex rank. -/
def pointIndexDistance (i : Fin (m + 2)) : ℤ :=
  finiteZeroRootDistance hm q (pointIndexEquiv hm q i, none)

theorem pointIndexDistance_zero :
    pointIndexDistance hm q 0 = finiteNegativeMinimum hm q + 1 := by
  unfold pointIndexDistance finiteZeroRootDistance finiteNegativeMinimum
  rw [pointIndexEquiv_zero]
  dsimp only
  have h0 : (C).contour.label ((C).vertex ⟨0, (C).size_pos⟩) = 0 :=
    planeSpatialContour_first_sourceLabel_zero _ _
  rw [CyclicLabelledContour.successorGraph_dist_point, h0, zero_sub]

theorem pointIndexDistance_visit (i : Fin (m + 2)) (hi : i ≠ 0) :
    pointIndexDistance hm q i =
      ((C).contour.successorGraph.dist (some ((C).vertex ⟨0, (C).size_pos⟩))
        (some ((C).vertex ((C).wrap (pointIndexClock q i)))) : ℤ) := by
  cases i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ k =>
    rw [pointIndexClock_succ, pointIndexDistance, pointIndexEquiv_succ]
    rfl

private instance spatialVertexClockFintype (t : BinaryTree (Fin 3)) :
    Fintype (PlaneSpatialVertex t 0) := by
  classical
  let l := (originalPlaneSpatialContour t 0).map (fun d => (d.visit.source, d.sourceLabel))
  exact Fintype.ofFinset l.toFinset (fun _ => List.mem_toFinset)

private theorem uniform_left {A : Type} [Fintype A] [Nonempty A] :
    (PMF.uniformOfFintype (A × A)).map Prod.fst = PMF.uniformOfFintype A := by
  classical
  ext q
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type_right]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [ENNReal.mul_inv (by simp) (by simp), mul_left_comm,
    ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

private theorem uniform_push {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : A ≃ B) : (PMF.uniformOfFintype A).map e = PMF.uniformOfFintype B := by
  classical
  ext x
  rw [PMF.map_apply, tsum_eq_single (e.symm x)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
  · intro i hi
    exact ite_eq_right (fun h => hi (e.eq_symm_apply.mpr h.symm))

/-- The finite uniform vertex marginal can be sampled by an independent
uniform rank of the fixed size, with no degree weighting. -/
theorem pointIndexDistance_law :
    (uniformVertexPair q).map (finiteZeroRootDistance hm q) =
      (PMF.uniformOfFintype (Fin (m + 2))).map (pointIndexDistance hm q) := by
  let f : PlaneTreePoint q → ℤ := fun x => finiteZeroRootDistance hm q (x, none)
  change (PMF.uniformOfFintype (PlaneTreePoint q × PlaneTreePoint q)).map (f ∘ Prod.fst) =
    (PMF.uniformOfFintype (Fin (m + 2))).map (f ∘ pointIndexEquiv hm q)
  rw [← PMF.map_comp, ← PMF.map_comp, uniform_left, uniform_push]

/-- Coupling on the exact original sample law with its normalized first-visit clock. -/
theorem original_plane_tree_uniform_rank_coupled :
    ∃ L : PMF (ℤ × ℤ),
      L.map Prod.fst = (uniformPlaneLabelledTree m).bind
        (fun t => (PMF.uniformOfFintype (Fin (m + 2))).map (pointIndexDistance hm t)) ∧
      L.map Prod.snd = (uniformPlaneLabelledTree m).map (finiteNegativeMinimum hm) ∧
      ∀ z ∈ L.support, z.2 ≤ z.1 ∧ z.1 ≤ z.2 + 1 := by
  simpa only [pointIndexDistance_law] using original_plane_tree_root_distance_coupled hm

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
