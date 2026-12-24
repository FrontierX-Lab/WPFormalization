import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextOrder

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

def shiftedKernel (j : ℕ) := (rationalKernel j : ℝ) / (2 * (j : ℝ) + 3)

def shiftedRow (U : ℕ → ℝ) (m : ℕ) :=
  ∑ j ∈ Finset.range (m + 1), shiftedKernel j * U (m - j)

theorem kernel_step (j : ℕ) :
    ((j : ℝ) + 1) * (rationalKernel (j + 1) : ℝ) = -shiftedKernel j := by
  unfold shiftedKernel rationalKernel
  rw [Nat.factorial_succ, oddFactorial_succ j, pow_succ]
  push_cast
  have ho : 0 < (oddFactorial j : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (oddFactorial_ne_zero _))
  field_simp

theorem kernel_difference (b : ℝ) (m j : ℕ) :
    (rationalKernel (j + 1) : ℝ) *
        ((((m : ℝ) - j) * (b - 2 * ((m : ℝ) - j - 1))) - ratioWeight b m) =
      (rationalKernel j : ℝ) + (b - 4 * m - 3) * shiftedKernel j := by
  have ht : (2 * (j : ℝ) + 3) * shiftedKernel j = (rationalKernel j : ℝ) := by
    exact mul_div_cancel₀ _ (by positivity)
  unfold ratioWeight
  linear_combination -(b - 4 * m + 2 * j) * kernel_step j + ht

theorem inverse_forward (u : ℕ → ℝ) (m : ℕ) : inverseRow (forwardRow u) m = u m := by
  let v := inverseRow (forwardRow u)
  have hv (n) : forwardRow v n = forwardRow u n := forward_inverse (forwardRow u) n
  change v m = u m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have he := hv m
    have h₀ : rationalTheta 0 = 1 := by
      simpa [rationalKernel_zero] using rational_convolution 0
    unfold forwardRow at he
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, h₀,
      Rat.cast_one, one_mul, one_mul] at he
    have hs : ∑ j ∈ Finset.range m, (rationalTheta (m - j) : ℝ) * v j =
        ∑ j ∈ Finset.range m, (rationalTheta (m - j) : ℝ) * u j :=
      Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj)]
    rw [hs] at he
    exact add_left_cancel he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
