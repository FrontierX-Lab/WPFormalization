import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMoment

/-! Read the first signed compact coefficient by differentiating the volume polynomial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology WP.External Filter MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d : ℕ}
local notation "E" => RealModel d


open Polynomial

theorem probe_cap_first {a : ℝ} (ha : 0 < a) (hd : 0 < d) (Q C : Alt d 2) :
    (∑ i : Fin d, probeWeight a 0 i *
      (liouville Q - liouville (Q - positiveNode a i • C))) =
      -deriv (fun z : ℝ => liouville (Q + z • -C)) 0 := by
  obtain ⟨p,hp,h⟩ := volume_polynomial_line Q (-C)
  have h₀ := h 0
  rw [zero_smul, add_zero] at h₀
  have h₁ (x : ℝ) : liouville (Q - x • C) = p.eval x := by
    rw [← h, smul_neg, sub_eq_add_neg]
  let c := fun k : ℕ => -p.coeff (k + 1)
  have he (x : ℝ) : p.eval 0 - p.eval x = ∑ k ∈ Finset.range d, x ^ (k + 1) * c k := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp) x, Finset.sum_range_succ',
      pow_zero, mul_one, coeff_zero_eq_eval_zero, add_comm _ (p.eval 0),
      sub_add_cancel_left, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold c
    rw [mul_neg, mul_comm]
  simp_rw [h₀, h₁, h, he]
  rw [probe_sum ha c hd, (p.hasDerivAt (0 : ℝ)).deriv,
    ← coeff_zero_eq_eval_zero, coeff_derivative]
  simp [c]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
