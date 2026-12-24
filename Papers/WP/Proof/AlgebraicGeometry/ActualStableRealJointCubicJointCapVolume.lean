import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapProbe

/-! Interpolation of a four-corner density extracts its mixed bidegree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open scoped _root_.Topology


open WP.Geometry.Cohomology ComplexEtale

variable {d : ℕ}

theorem probe_corner (Q E T : Alt d 2) :
    probe d (fun i j =>
      liouville (Q + (node i • E + node j • T)) - liouville (Q + (node i • E + (0 : ℝ) • T)) -
      (liouville (Q + ((0 : ℝ) • E + node j • T)) -
        liouville (Q + ((0 : ℝ) • E + (0 : ℝ) • T)))) =
      fixedVolume Q E T 2 2 := by
  have hz : (∑ i : Fin (d + 1), fixedWeight 2 i) = 0 := by
    simpa using (fixed_power (d := d) (m := 0) (Nat.zero_le d))
  simp only [probe,zero_smul,zero_add,add_zero,← add_assoc,mul_sub,
    Finset.sum_sub_distrib, mul_assoc,← Finset.mul_sum,fixed_weight_volume]
  simp only [← Finset.sum_mul,hz,zero_mul,mul_zero,Finset.sum_const_zero,sub_zero,fixedVolume]

theorem weighted_probe (w : ℝ) (Q E T : Alt d 2) :
    probe d (fun i j =>
      w * liouville (Q + (node i • E + node j • T)) -
      w * liouville (Q + (node i • E + (0 : ℝ) • T)) -
      (w * liouville (Q + ((0 : ℝ) • E + node j • T)) -
        w * liouville (Q + ((0 : ℝ) • E + (0 : ℝ) • T)))) =
      w * fixedVolume Q E T 2 2 := by
  rw [← probe_corner,probe,probe,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub,← mul_sub,← mul_sub,mul_left_comm]


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
