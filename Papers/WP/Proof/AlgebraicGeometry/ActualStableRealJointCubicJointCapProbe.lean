import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedPolynomial
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointMomentCoefficient

/-! The two second-order interpolation weights recover the mixed moment limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open scoped _root_.Topology

variable {d : ℕ}

def radius (i : Fin (d + 1)) : ℝ := Real.sqrt (2 * node i)

theorem radius_sq (i : Fin (d + 1)) : radius i ^ 2 / 2 = node i := by
  rw [radius, Real.sq_sqrt (by unfold node; positivity)]
  ring

theorem fixed_power {m : ℕ} (hm : m ≤ d) :
    (∑ i : Fin (d + 1), fixedWeight 2 i * (node i) ^ m) =
      if m = 2 then 1 else 0 := by
  have h := fixed_weight_coeff (d := d) (Polynomial.X ^ m)
    (by simpa only [Polynomial.natDegree_X_pow] using hm) 2
  simpa only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow, eq_comm] using h

theorem fixed_factor {j : ℕ} (hj : j + 1 ≤ d) :
    (∑ i : Fin (d + 1), fixedWeight 2 i * momentPower (j + 1) (node i)) =
      if j = 1 then (1 / 2 : ℝ) else 0 := by
  simp only [momentPower, ← mul_div_assoc, ← Finset.sum_div, fixed_power hj]
  by_cases h : j = 1
  · subst j
    norm_num [Nat.factorial]
  simp [h,show j + 1 ≠ 2 by omega]

def probe (d : ℕ) (f : Fin (d + 1) → Fin (d + 1) → ℝ) : ℝ :=
  ∑ i, ∑ j, fixedWeight 2 i * fixedWeight 2 j * f i j

theorem probe_single (a : ℝ) {p q : ℕ} (hp : p + 1 ≤ d) (hq : q + 1 ≤ d) :
    probe d (fun i j => a * (momentPower (q+1) (node j) * momentPower (p+1) (node i))) =
      if p = 1 ∧ q = 1 then a / 4 else 0 := by
  have he : probe d (fun i j => a * (momentPower (q+1) (node j) *
      momentPower (p+1) (node i))) =
      a * ((∑ i : Fin (d+1), fixedWeight 2 i * momentPower (p+1) (node i)) *
        ∑ j : Fin (d+1), fixedWeight 2 j * momentPower (q+1) (node j)) := by
    rw [probe,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he, fixed_factor hp, fixed_factor hq]
  by_cases ha : p = 1
  · by_cases hb : q = 1
    · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ⟨ha,hb⟩]
      ring
    simp [hb]
  simp [ha]


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
