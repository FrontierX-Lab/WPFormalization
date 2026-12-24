import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendProbe
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngularPolynomial

/-! Extract the quadratic curvature term of a volume difference at positive cut levels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology WP.External

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree Polynomial

variable {d : ℕ}

/-- Extract the signed second coefficient even when the volume has degree below two. -/
theorem probe_cap_polynomial {a : ℝ} (ha : 0 < a) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ d) :
    (∑ i : Fin d, probeWeight a 1 i * (p.eval 0 - p.eval (-positiveNode a i))) =
      -p.coeff 2 := by
  let c := fun k : ℕ => -((-1 : ℝ) ^ (k + 1) * p.coeff (k + 1))
  have he (x : ℝ) : p.eval 0 - p.eval (-x) =
      ∑ k ∈ Finset.range d, x ^ (k + 1) * c k := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp) (-x), Finset.sum_range_succ',
      pow_zero, mul_one, coeff_zero_eq_eval_zero, add_comm _ (p.eval 0),
      sub_add_cancel_left, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show -x = -1 * x by ring, mul_pow]
    dsimp [c]
    ring
  simp_rw [he]
  by_cases h : 1 < d
  · simpa [c] using probe_sum ha c h
  rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < 2), neg_zero]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [probe_power ha 1 k hk', ite_eq_right (by omega : 1 ≠ k), zero_mul]

/-- Sign convention for the cap removed from the initial volume. -/
def capSquare (Q T : Alt d 2) : ℝ := -((volume_polynomial_line Q T).choose.coeff 2)

theorem probe_cap_square {a : ℝ} (ha : 0 < a) (Q T : Alt d 2) :
    (∑ i : Fin d, probeWeight a 1 i *
      (liouville Q - liouville (Q - positiveNode a i • T))) = capSquare Q T := by
  obtain ⟨hp, h⟩ := (volume_polynomial_line Q T).choose_spec
  have h₀ := h 0
  rw [zero_smul, add_zero] at h₀
  have h₁ (x : ℝ) : liouville (Q - x • T) = (volume_polynomial_line Q T).choose.eval (-x) := by
    rw [← h, neg_smul, sub_eq_add_neg]
  simp_rw [h₀, h₁]
  exact probe_cap_polynomial ha _ hp

theorem capSquare_zero (Q : Alt d 2) : capSquare Q 0 = 0 := by
  rw [← probe_cap_square (a := 1) one_pos]
  simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
