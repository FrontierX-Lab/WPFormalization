import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLabelProjection
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkInterpolation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkProduct
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkMoment

/-! A conditional twenty-fourth moment bound on every original contour mesh. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal unitInterval

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
open WP.V5.Brownian.BC WP.V5.Brownian.BC.OrdinaryOffspring OddBridge

variable {m : ℕ}

local notation "Slot" => Fin (2 * m + 1)
local notation "X" => Fin m → Fin 3

private theorem grid_difference (hm : 0 < m) (q : PlaneShape m) (f : X) (i j : Slot) :
    planeLabelPath hm (scale m) (q, f) (actualMarkedBridgeArityGridTime
      (n := 2 * m) (m := j.val) (Nat.le_of_lt_succ j.isLt)) -
    planeLabelPath hm (scale m) (q, f) (actualMarkedBridgeArityGridTime
      (n := 2 * m) (m := i.val) (Nat.le_of_lt_succ i.isLt)) =
    ∑ r, weights q i j r * step (f r) := by
  rw [planeLabelPath_coeffs hm _ _ _ j, planeLabelPath_coeffs hm _ _ _ i,
    ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [weights, step, ← sub_mul, mul_assoc]

def tailCost (L : ℝ) := max (24 ^ 12) (momentCost * (390 * L) ^ 12 * 2 ^ 24)

theorem tailCost_nonneg (L : ℝ) : 0 ≤ tailCost L :=
  le_trans (by positivity) (le_max_left _ _)

private theorem small_tail (k : ℕ) (L v e : ℝ) (hv : 0 < v) (he : e ^ 2 ≤ 6 * (1 / 2 : ℝ) ^ k)
    (hve : v ≤ 2 * e) : 1 ≤ tailCost L * (1 / 2 : ℝ) ^ (12 * k) / v ^ 24 := by
  apply (le_div_iff₀ (pow_pos hv 24)).mpr
  rw [one_mul, show (24 : ℕ) = 2 * 12 by decide, pow_mul,
    Nat.mul_comm 12 k, pow_mul]
  have h₂ : v ^ 2 ≤ 24 * (1 / 2 : ℝ) ^ k :=
    (pow_le_pow_left₀ hv.le hve 2).trans (by linarith)
  exact (pow_le_pow_left₀ (sq_nonneg _) h₂ 12).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

private theorem large_tail (k : ℕ) (L v : ℝ) (hv : 0 < v) :
    momentCost * (390 * L * (1 / 2 : ℝ) ^ k) ^ 12 / (v / 2) ^ 24 ≤
      tailCost L * (1 / 2 : ℝ) ^ (12 * k) / v ^ 24 := by
  rw [div_pow v 2, div_div_eq_mul_div, Nat.mul_comm 12 k, pow_mul, mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show momentCost * ((390 * L) ^ 12 * ((1 / 2 : ℝ) ^ k) ^ 12) * 2 ^ 24 =
      momentCost * (390 * L) ^ 12 * 2 ^ 24 * ((1 / 2 : ℝ) ^ k) ^ 12 by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem conditional_tail (hm : 0 < m) (L : ℝ) (hL : 0 < L) (w : OddBridge m)
    (hw : w.rootedPath.1 ∈ actualMarkedArityMeshBounded L) (k : ℕ)
    (i : Fin (32 ^ k)) (v : ℝ) (hv : 0 < v) :
    (PMF.uniformOfFintype (Fin m → Fin 3)).toMeasure
      {f | v ≤ |sample hm (w, f) (spatialMeshTime k (i.val + 1)) -
        sample hm (w, f) (spatialMeshTime k i.val)|} ≤
      ENNReal.ofReal (tailCost L * (1 / 2 : ℝ) ^ (12 * k) / v ^ 24) := by
  let s := spatialMeshTime k i.val
  let t := spatialMeshTime k (i.val + 1)
  have ht : (t : ℝ) - s = (1 / 32 : ℝ) ^ k := by
    rw [one_div, inv_pow]
    exact spatialMeshTime_step i.isLt
  have hst : s ≤ t := show (s : ℝ) ≤ t from sub_nonneg.mp (ht.symm ▸ by positivity)
  let e := 2 * scale m * min 1 (((2 * m : ℕ) : ℝ) * (1 / 32 : ℝ) ^ k)
  by_cases hve : v ≤ 2 * e
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (small_tail k L v e hv (fractional_bound m k) hve)
  obtain ⟨p, r, hpr, hgap, hbound⟩ := interpolation_gap hm (scale m) (scale_pos m).le s t hst
  rw [ht] at hgap
  have hgap' := hgap.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity))
  have ha := weight_cost hm w hw hL.le k p r hpr hgap'
  apply le_trans _ (ENNReal.ofReal_le_ofReal (large_tail k L v hv))
  apply le_trans _ (tail _ (by positivity) (half_pos hv) ha)
  apply measure_mono
  intro f hf
  have hb := hbound ((vervaat m w).1, f)
  rw [grid_difference hm _ _ p r, ht] at hb
  have hd := le_trans hf hb
  change v ≤ |∑ x, weights (vervaat m w).1 p r x * step (f x)| + e at hd
  exact show v / 2 ≤ |∑ x, weights (vervaat m w).1 p r x * step (f x)| by linarith

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
