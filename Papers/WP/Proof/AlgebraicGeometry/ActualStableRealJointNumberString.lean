import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointClosedMeasured
import Papers.WP.Proof.Intersection.ShiftedStringDerivative
import Papers.WP.Proof.HigherOrder.ShiftedDilaton
import Papers.WP.Proof.Analysis.RealKernelRoot
import Papers.WP.Proof.Volumes.BoundaryPolynomial

/-! String at the zero of the one-mark polynomial, using a common finite background. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical

open WP.External

variable {g : ℕ} (P : WP.PsiTheory) (h : WP.Stable g 0)


def times (N : ℕ) (i : Fin N) : ℝ :=
  -(iteratedDeriv (i.val+2) WP.X 0).re * r 0 ^ (i.val+1)

include h in
theorem insertion_value (d : ℕ) (hd : d ≤ WP.dimension g 1) :
    normalized P g [d] 0 = (oddFactorial d : ℝ) *
      zeroInsertionSum P g 0 (WP.dimension g 1) (WP.dimension g 1)
        (WP.dimension g 1 - d) (complexity g 0) d 1 (times _) := by
  have hs : WP.Stable g [d].length := by
    unfold WP.Stable at h ⊢
    simp only [List.length_cons, List.length_nil]
    omega
  have hd' : [d].sum ≤ WP.dimension g [d].length := by simpa using hd
  have he : deficit g [d] ≤ WP.dimension g 1 := by simp [deficit]
  rw [← finiteBackgroundAmplitude_normalized_interior_of_le P g [d] 0
    ⟨le_rfl, y₀_pos⟩ hs hd' _ _ he he]
  simp only [finiteBackgroundAmplitude, doubleWeight, List.map_cons, List.map_nil,
    Int.ofNat_eq_natCast, Int.toNat_natCast, List.prod_cons, List.prod_nil, mul_one,
    zeroInsertionSum, List.replicate_zero, List.cons_append, List.nil_append, one_pow,
    div_one, times, a_zero, deficit, List.sum_cons, List.sum_nil, add_zero,
    List.length_cons, List.length_nil]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

include h in
theorem empty_value :
    normalized P g [0] 0 =
      zeroRawAmplitude P g 1 (WP.dimension g 1) (WP.dimension g 1)
        (WP.dimension g 1) 1 (times _) := by
  rw [insertion_value P h 0 (Nat.zero_le _)]
  have hzero : oddFactorial 0 = 1 := by norm_num [oddFactorial]
  simp only [Nat.sub_zero, hzero, Nat.cast_one, one_mul, zeroInsertionSum,
    zeroRawAmplitude, List.replicate_zero, List.replicate_one, List.cons_append,
    List.nil_append, Nat.cast_zero, one_pow, div_one]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical
