import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselQuotient

/-! Finite convolution bounds with first moments. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

def psum (U : PowerSeries ℝ) (n : ℕ) := ∑ i ∈ Finset.range (n + 1), cf i U

def geom : PowerSeries ℝ := mk fun _ => 1

def wt (U : PowerSeries ℝ) : PowerSeries ℝ :=
  mk fun i => ((i : ℝ) + 1) * cf i U

theorem cf_wt (U : PowerSeries ℝ) (i : ℕ) :
    cf i (wt U) = ((i : ℝ) + 1) * cf i U := coeff_mk _ _

theorem wt_nonneg {U : PowerSeries ℝ} (hu : ∀ i, 0 ≤ cf i U) (i : ℕ) :
    0 ≤ cf i (wt U) := by
  rw [cf_wt]
  exact mul_nonneg (by positivity) (hu i)

theorem psum_eq (U : PowerSeries ℝ) (n : ℕ) : psum U n = cf n (U * geom) := by
  simp [cf_mul, psum, geom]

theorem psum_nonneg {U : PowerSeries ℝ} (hu : ∀ i, 0 ≤ cf i U) (n : ℕ) :
    0 ≤ psum U n := Finset.sum_nonneg fun i _ => hu i

theorem psum_mono {U : PowerSeries ℝ} (hu : ∀ i, 0 ≤ cf i U) :
    Monotone (psum U) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    (fun i _ _ => hu i)

theorem psum_mul {U V : PowerSeries ℝ} (hu : ∀ i, 0 ≤ cf i U) (hv : ∀ i, 0 ≤ cf i V)
    (n : ℕ) : psum (U * V) n ≤ psum U n * psum V n := by
  rw [psum_eq (U * V), mul_assoc, cf_mul]
  simp_rw [← psum_eq V]
  rw [psum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (psum_mono hv (Nat.sub_le n i)) (hu i)

theorem cf_two (U V : PowerSeries ℝ) (n : ℕ) :
    ((n : ℝ) + 2) * cf n (U * V) = cf n (wt U * V) + cf n (U * wt V) := by
  rw [cf_mul, cf_mul, cf_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [cf_wt, cf_wt, Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  ring

theorem psum_P (r n : ℕ) :
    psum (P r) (n + 1) = b r * psum (P r * P (r + 1)) n + 1 := by
  rw [psum, Finset.sum_range_succ', P_zero, psum, Finset.mul_sum]
  simp only [P_succ]

theorem psum_wt_P (r n : ℕ) :
    psum (wt (P r)) (n + 1) =
      b r * (psum (wt (P r) * P (r + 1)) n + psum (P r * wt (P (r + 1))) n) + 1 := by
  rw [psum, Finset.sum_range_succ', cf_wt, P_zero, Nat.cast_zero, zero_add, mul_one,
    psum, psum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg (· + 1) (Finset.sum_congr rfl fun j _ => ?_)
  rw [cf_wt, P_succ, ← cf_two, Nat.cast_add, Nat.cast_one]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
