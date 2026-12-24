import Papers.WP.Proof.Geometry.PeriodicCutoffs.Sums
import Mathlib.Topology.Algebra.InfiniteSum.Ring

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace WP.V5.Stage1.PeriodicPartition

theorem smoothTransition_deriv_zero_left (u : ℝ) (hu : u ≤ 0) :
    deriv Real.smoothTransition u = 0 := by
  have hm : IsLocalMin Real.smoothTransition u := by
    apply Eventually.of_forall
    intro v
    rw [Real.smoothTransition.zero_of_nonpos hu]
    exact Real.smoothTransition.nonneg v
  exact hm.deriv_eq_zero

theorem smoothTransition_deriv_zero_right (u : ℝ) (hu : 1 ≤ u) :
    deriv Real.smoothTransition u = 0 := by
  have hm : IsLocalMax Real.smoothTransition u := by
    apply Eventually.of_forall
    intro v
    rw [Real.smoothTransition.one_of_one_le hu]
    exact Real.smoothTransition.le_one v
  exact hm.deriv_eq_zero

/-- Exact derivative of the chosen weight, including the flat endpoints. -/
theorem periodWeight_derivative (L u : ℝ) :
    deriv (periodWeight L) u =
      (deriv Real.smoothTransition (u/L+1) - deriv Real.smoothTransition (u/L))/L := by
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff : ContDiff ℝ 1 _).differentiable (by simp)
  have h1 := (hd (u/L+1)).hasDerivAt.comp u
    (((hasDerivAt_id u).div_const L).add_const 1)
  have h0 := (hd (u/L)).hasDerivAt.comp u ((hasDerivAt_id u).div_const L)
  have h := h1.sub h0
  change HasDerivAt (periodWeight L) _ u at h
  rw [h.deriv]
  ring

theorem periodWeight_derivative_zero_left (L u : ℝ) (hL : 0 < L) (hu : u ≤ -L) :
    deriv (periodWeight L) u = 0 := by
  have h : u/L ≤ -1 := (div_le_iff₀ hL).mpr (by linarith)
  rw [periodWeight_derivative,
    smoothTransition_deriv_zero_left _ (by linarith),
    smoothTransition_deriv_zero_left _ (by linarith)]
  simp

theorem periodWeight_derivative_zero_right (L u : ℝ) (hL : 0 < L) (hu : L ≤ u) :
    deriv (periodWeight L) u = 0 := by
  have h : 1 ≤ u/L := (le_div_iff₀ hL).mpr (by simpa using hu)
  rw [periodWeight_derivative,
    smoothTransition_deriv_zero_right _ (by linarith),
    smoothTransition_deriv_zero_right _ h]
  simp

/-- Derivative cancellation is proved on the entire closed period. -/
theorem periodWeight_derivative_two_terms (L u : ℝ) (hL : 0 < L) (hu : u ∈ Icc 0 L) :
    deriv (periodWeight L) u + deriv (periodWeight L) (u-L) = 0 := by
  have hr : (u-L)/L+1 = u/L := by field_simp; ring
  have h0 : (u-L)/L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu.2) hL.le
  have h1 : 1 ≤ u/L+1 := by have := div_nonneg hu.1 hL.le; linarith
  simp only [periodWeight_derivative, hr,
    smoothTransition_deriv_zero_left _ h0, smoothTransition_deriv_zero_right _ h1]
  ring

/-- Exact seam/bulk derivative cancellation for the same genuine partition.
No limit, new cutoff field or assumed cancellation enters the statement. -/
theorem actual_periodWeight_derivative_periodization (L : ℝ) (hL : 0 < L) (u : ℝ) :
    (∑' k : ℤ, deriv (periodWeight L) (u+k*L)) = 0 :=
  translated_tsum_constant_of_two_terms (deriv (periodWeight L)) L 0 hL
    (fun s hs => periodWeight_derivative_zero_left L s hL hs)
    (fun s hs => periodWeight_derivative_zero_right L s hL hs)
    (fun s hs => periodWeight_derivative_two_terms L s hL hs) u

/-- Genuine HasSum: the identity is not an undefined-tsum convention. -/
theorem actual_periodWeight_hasSum (L : ℝ) (hL : 0 < L) (u : ℝ) :
    HasSum (fun k : ℤ => periodWeight L (u+k*L)) 1 := by
  have hs := translated_summable (periodWeight L) L hL
    (fun s hs => periodWeight_zero_left L s hL hs)
    (fun s hs => periodWeight_zero_right L s hL hs) u
  simpa only [actual_periodWeight_periodization L hL u] using hs.hasSum

/-- The derivative series likewise has finite support and genuine sum zero. -/
theorem actual_periodWeight_derivative_hasSum (L : ℝ) (hL : 0 < L) (u : ℝ) :
    HasSum (fun k : ℤ => deriv (periodWeight L) (u+k*L)) 0 := by
  have hs := translated_summable (deriv (periodWeight L)) L hL
    (fun s hs => periodWeight_derivative_zero_left L s hL hs)
    (fun s hs => periodWeight_derivative_zero_right L s hL hs) u
  simpa only [actual_periodWeight_derivative_periodization L hL u] using hs.hasSum

theorem actual_periodWeight_weighted_normalization (L : ℝ) (hL : 0 < L) (u b : ℝ) :
    (∑' k : ℤ, periodWeight L (u+k*L) * b) = b := by
  rw [tsum_mul_right, actual_periodWeight_periodization L hL u, one_mul]

theorem actual_periodWeight_weighted_derivative_cancellation
    (L : ℝ) (hL : 0 < L) (u b : ℝ) :
    (∑' k : ℤ, deriv (periodWeight L) (u+k*L) * b) = 0 := by
  rw [tsum_mul_right, actual_periodWeight_derivative_periodization L hL u, zero_mul]

end WP.V5.Stage1.PeriodicPartition
