import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleUnit

/-! Positive finite sums for a countable physical cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery


variable {I : Type} (e : I ↪ ℕ) (w : I → ℝ) (c : I → ℂ)

def coeff (i : I) := allocation e w i * w i

def mixture := ∑' i : I, coeff e w i • c i

theorem mixture_eq {j : I} (hj : 1 ≤ w j) :
    mixture e w c = ∑ i ∈ before e (e j + 1), coeff e w i • c i := by
  apply tsum_eq_sum
  intro i hi
  rw [mem_before] at hi
  simp [coeff,allocation_stop e hj (show e j < e i by omega)]

theorem mixture_dist {j : I} (hj : 1 ≤ w j) (hw : ∀ i, 0 ≤ w i)
    {z : ℂ} {d : ℝ} (hd : ∀ i, w i ≠ 0 → ‖c i - z‖ ≤ d) :
    ‖mixture e w c - z‖ ≤ d := by
  let s := before e (e j + 1)
  have hs : ∑ i ∈ s, coeff e w i = 1 := by
    unfold coeff s
    rw [allocation_sum,Finset.prod_eq_zero (mem_before e |>.mpr (Nat.lt_succ_self (e j)))
      (by rw [activate_one hj,sub_self]),sub_zero]
  have h (i : I) : ‖coeff e w i • (c i - z)‖ ≤ coeff e w i * d := by
    by_cases hi : w i = 0
    · simp [coeff,hi]
    have hn : 0 ≤ coeff e w i := mul_nonneg (allocation_nonneg e hw _) (hw _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (hd i hi) hn
  have he : mixture e w c - z = ∑ i ∈ s, coeff e w i • (c i - z) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_smul,hs,one_smul,mixture_eq e w c hj]
  rw [he]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans
    (by rw [← Finset.sum_mul,hs,one_mul]))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
