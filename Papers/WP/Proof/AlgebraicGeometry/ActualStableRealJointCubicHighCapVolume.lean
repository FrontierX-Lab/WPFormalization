import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighCapProbe

/-! The signed corner weights integrate the two mixed Liouville coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.HighCap

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open scoped _root_.Topology

open JointCap

variable {d m n g : ℕ}

open WP.Geometry.Cohomology ComplexEtale

theorem weight_sum (p : ℕ) :
    (∑ i : Fin (d + 1), fixedWeight (p+1) i) = 0 := by
  simpa using (fixed_monomial (d := d) (p+1) (r := 0) (Nat.zero_le d))

def dual (d p q : ℕ) (f : Fin (d + 1) → Fin (d + 1) → ℝ) : ℝ :=
  ∑ i, ∑ j, fixedWeight (p+1) i * fixedWeight (q+1) j * f i j


theorem volume_corner (p q : ℕ) (Q E T : Alt d 2) :
    dual d p q (fun i j =>
      liouville (Q + (node i • E + node j • T)) - liouville (Q + (node i • E + (0 : ℝ) • T)) -
      (liouville (Q + ((0 : ℝ) • E + node j • T)) -
        liouville (Q + ((0 : ℝ) • E + (0 : ℝ) • T)))) =
      fixedVolume Q E T (p + 1) (q + 1) := by
  simp only [dual,zero_smul,zero_add,add_zero,← add_assoc,mul_sub,
    Finset.sum_sub_distrib, mul_assoc,← Finset.mul_sum,fixed_weight_volume]
  simp only [← Finset.sum_mul,weight_sum,zero_mul,mul_zero,
    Finset.sum_const_zero,sub_zero,fixedVolume]

theorem weighted_volume (p q : ℕ) (w : ℝ) (Q E T : Alt d 2) :
    dual d p q (fun i j =>
      w * liouville (Q + (node i • E + node j • T)) -
      w * liouville (Q + (node i • E + (0 : ℝ) • T)) -
      (w * liouville (Q + ((0 : ℝ) • E + node j • T)) -
        w * liouville (Q + ((0 : ℝ) • E + (0 : ℝ) • T)))) =
      w * fixedVolume Q E T (p + 1) (q + 1) := by
  rw [← volume_corner,dual,dual,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub,← mul_sub,← mul_sub,mul_left_comm]


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.HighCap
