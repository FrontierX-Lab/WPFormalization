import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendDeficit

/-! Recover each coefficient of the integrated error from physical nodes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Descendant Physical Physical.Weak Drop.MeasuredCut Quintic
open Filter
open scoped _root_.Topology

open Set

def stepMass (d : ℕ) (c : ℕ → ℝ) (b : ℝ) :=
  ∑ k ∈ Finset.range d, c k / ((k : ℝ) + 1) * b ^ (k+1)

theorem step_primitive (k : ℕ) (c x : ℝ) :
    HasDerivAt (fun t : ℝ => c / ((k : ℝ) + 1) * (t ^ 2 / 2) ^ (k+1))
      (x * (c * (x ^ 2 / 2) ^ k)) x := by
  convert ((((hasDerivAt_id' x).pow 2).div_const 2).pow (k+1)).const_mul
    (c / ((k : ℝ) + 1)) using 1
  norm_num
  field_simp

theorem step_integral (d : ℕ) (c : ℕ → ℝ) (R : ℝ) :
    (∫ x in (0 : ℝ)..R, x * (∑ k ∈ Finset.range d, c k * (x ^ 2 / 2) ^ k)) =
      stepMass d c (R ^ 2 / 2) := by
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hc : Continuous (fun x : ℝ => x * (c k * (x ^ 2 / 2) ^ k)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => step_primitive k (c k) x) (hc.intervalIntegrable 0 R)]
    simp
  · intro k _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem step_probe {a : ℝ} (ha : 0 < a) {d j : ℕ} (hj : j < d) (c : ℕ → ℝ) :
    (∑ i : Fin d, probeWeight a j i * stepMass d c (positiveNode a i)) =
      c j / ((j : ℝ) + 1) := by
  simp only [stepMass,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp_rw [mul_left_comm (probeWeight a j _) (c j / _)]
    rw [← Finset.mul_sum,probe_power ha j j hj,ite_eq_left rfl,mul_one]
  intro k hk hn
  simp_rw [mul_left_comm (probeWeight a j _) (c k / _)]
  rw [← Finset.mul_sum,probe_power ha j k (Finset.mem_range.mp hk),
    ite_eq_right (Ne.symm hn),mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
