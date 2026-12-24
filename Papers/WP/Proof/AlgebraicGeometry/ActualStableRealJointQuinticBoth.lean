import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticWideCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSlopeLayer

/-! The two separating genera retained in every measured discrepancy. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal WP.Analysis.DifferentialPolynomials

variable (P : PsiTheory)

theorem two_sides (L : List ℤ) (hw : ∀ i ∈ L, 2 ≤ i) :
    residual L =
      (2 * (5 : ℝ) + L.length - 1) * defect P 5 (0 :: L) -
        defect P 4 (0 :: 0 :: 0 :: 0 :: L) / 12 - (edgeSum P 1 L + edgeSum P 2 L) := by
  have b := numerical_boundary P 5 (by decide) L hw
  rw [← both_edges, separating, defect, mul_sub, residual]
  push_cast at b
  rw [b]
  ring

theorem at_five (h : Slope.Tests 5) (m : ℤ) (d : List ℤ)
    (hm : 2 ≤ m) (hd : ∀ i ∈ d, 2 ≤ i ∧ i ≤ m)
    (ht : (m :: d).sum = 3 * (5 : ℤ) - 3 + (m :: d).length)
    (hr : ∃ i ∈ d, 3 ≤ i) : residual ((m+1) :: d) = 0 := by
  have a := h m d hm hd ht hr
  simpa [residual,sub_eq_zero] using a

theorem cubic_defect :
    3 * defect P 3 [5, 3] + defect P 3 [4, 4] = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := Cubic.solved P (Cubic.measured_rows P)
  have ht : 3 * defect P 3 [3, 5] = -defect P 3 [4, 4] := by
    simpa [mixedGap,KMZ.mass,backgrounds_zero,backgroundDegrees,signed] using h
  rw [defect_perm P 3 [5,3] [3,5] (by decide),ht,neg_add_cancel]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
