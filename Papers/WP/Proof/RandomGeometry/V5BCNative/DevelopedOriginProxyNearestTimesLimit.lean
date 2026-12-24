import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourNearestLeafGap
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginUniformLeafNetLaw

/-! On the same physical good events the true nearest ordinary leaf
times converge to the given original contour times. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set Filter
open scoped unitInterval Topology

namespace WP.V5.Brownian.BC

open Common CyclicReroot FirstCut WPQStarClassCoupling

/-- The ordinary nearest-visit time is uniformly close to its argument
under the exact deterministic cutoff used by the physical geometry. -/
theorem original_nearest_leaf_time_error_of_contour_branch
    (t : StrictFiniteTree 0) (s : I) (hN : 2 ≤ t.val.1.numLeaves)
    (hBranch : maxExtremeBranchLength (decode t.val.1 t.val.2) <
      originalContourBranchCutoff t.val.1.numLeaves) :
    let N := t.val.1.numLeaves
    let T := actualFiniteContourLeafTimes N t
    dist (nearestLeafTime T s) s ≤ 8*((N:ℝ)+1)^(-(7/8:ℝ)) := by
  intro N T
  let D := (finiteContourOppositeVisits t.val).length
  let x := (N:ℝ)+1
  let H := maxExtremeBranchLength (decode t.val.1 t.val.2)
  have hN₁ : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hx : 0 < x := zero_lt_one.trans_le hN₁
  have hD : x ≤ (D:ℝ) := by
    have he : D = 4*N-2 := (finiteContourOppositeVisits_length t.val).trans (finiteContourEdgeVisits_length t.val)
    have h : N+1 ≤ D := by omega
    simpa only [x,Nat.cast_add,Nat.cast_one] using (Nat.cast_le.mpr h : ((N+1:ℕ):ℝ) ≤ (D:ℝ))
  let i := nearestLeafIndex T s
  have hStep := actualOppositeContour_nearestLeaf_step_bound t (unitInterval.symm s)
  have hIdx : nearestLeafIndex (actualOppositeContourLeafTimes N t) (unitInterval.symm s) = i :=
    nearestLeafIndex_opposite_clock T s
  change (D:ℝ)*|((unitInterval.symm s:I):ℝ)-
    ((unitInterval.symm (T (nearestLeafIndex (actualOppositeContourLeafTimes N t) (unitInterval.symm s))):I):ℝ)| ≤
    2*(H:ℝ)+4 at hStep
  rw [hIdx] at hStep
  change (D:ℝ)*|1-(s:ℝ)-(1-(T i:ℝ))| ≤ 2*(H:ℝ)+4 at hStep
  rw [show 1-(s:ℝ)-(1-(T i:ℝ)) = (T i:ℝ)-s by ring] at hStep
  have hB : (H:ℝ) ≤ (N:ℝ)^(1/8:ℝ)+1 := by
    have hC : (H:ℝ) ≤ (originalContourBranchCutoff N:ℝ) := Nat.cast_le.mpr hBranch.le
    exact hC.trans (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg N) _)).le
  have hRN : (N:ℝ)^(1/8:ℝ) ≤ x^(1/8:ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg N) (le_add_of_nonneg_right zero_le_one) (by norm_num)
  have hX : 1 ≤ x^(1/8:ℝ) := Real.one_le_rpow hN₁ (by norm_num)
  have hR : 2*(H:ℝ)+4 ≤ 8*x^(1/8:ℝ) := by linarith only [hB,hRN,hX]
  have hMul := (mul_le_mul_of_nonneg_right hD (abs_nonneg ((T i:ℝ)-s))).trans (hStep.trans hR)
  change dist (T i:ℝ) (s:ℝ) ≤ _
  rw [Real.dist_eq]
  have hPow : (8*x^(-(7/8:ℝ)))*x = 8*x^(1/8:ℝ) := by
    calc
      _ = 8*(x^(-(7/8:ℝ))*x^(1:ℝ)) := by rw [Real.rpow_one,mul_assoc]
      _ = _ := by rw [←Real.rpow_add hx]; norm_num
  apply (le_of_mul_le_mul_right ?_ hx)
  rw [hPow,mul_comm _ x]
  exact hMul

/-- Along the same coupled sample, the actual nearest original leaf
time tends to each given contour argument. -/
theorem original_nearest_leaf_time_tendsto_of_path_good
    (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (hGood : ∀ᶠ n in atTop, OriginalFiniteContourPathGood (tree n).val.1.numLeaves (tree n))
    (s : I) :
    Tendsto (fun n => nearestLeafTime (actualFiniteContourLeafTimes (tree n).val.1.numLeaves (tree n)) s)
      atTop (𝓝 s) := by
  let x (n : ℕ) := ((tree n).val.1.numLeaves:ℝ)+1
  have hX : Tendsto x atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hSize)
  have hScale : Tendsto (fun n => 8*(x n)^(-(7/8:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 7/8)).comp hX).const_mul (8:ℝ)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hGood,hScale.eventually (Iio_mem_nhds hε)] with n hG hE
  exact (original_nearest_leaf_time_error_of_contour_branch (tree n) s hG.1 (lt_of_not_ge hG.2.2.2)).trans_lt hE

end WP.V5.Brownian.BC
