import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicAxisBoundInput

/-! The cusp parameters lift every axis test to a formal power series identity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound

open Universal

open WP.Analysis.DifferentialPolynomials PowerSeries
local notation "P" => topologicalPsiTheory

theorem series_zero_of_tests {g : ℕ} (hg : 3 ≤ g) (H : Tests g) (d : List ℕ) (m : ℕ)
    (ha : active d ≤ (g - 1) / 2) (hs : m + d.sum = (3 * g - 3) + d.length) :
    series P g d m = 0 := by
  apply PowerSeries.ext
  intro k
  rw [map_zero]
  induction k using Nat.strong_induction_on generalizing d m with
  | h k ih =>
    cases k with
    | zero =>
      rw [coeff_zero_eq_constantCoeff,series_zero]
      exact mixed_zero hg H d m ha hs
    | succ k =>
      have he := ih k (Nat.lt_succ_self k) (0 :: d) (m+1) (by simpa [active] using ha)
        (by rw [List.sum_cons,List.length_cons]; omega)
      rw [series_step P g hg,map_add,map_add,coeff_derivative,coeff_mul] at he
      have hz : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          (PowerSeries.coeff p.1 ((((2*g-2 : ℕ) : PowerSeries ℝ) +
            (d.length : PowerSeries ℝ)) * Bessel.b 0)) *
            PowerSeries.coeff p.2 (series P g d m)) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [ih p.2 (by omega) d m ha hs,mul_zero]
      rw [hz,add_zero,map_sum] at he
      have hu : (∑ j ∈ Finset.range d.length, PowerSeries.coeff k
          (if d[j]! = 0 then 0 else series P g (d.set j (d[j]! - 1)) (m+1))) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        split
        · exact map_zero _
        next hn =>
          obtain ⟨ht,hv⟩ := active_lower d (Finset.mem_range.mp hj) hn
          exact ih k (Nat.lt_succ_self k) _ _ (ht.trans ha) (by rw [List.length_set]; omega)
      rw [hu,zero_add] at he
      exact (mul_eq_zero.mp he).resolve_right (by positivity)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound
