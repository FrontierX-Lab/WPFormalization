import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentVariation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentFirst

/-! The coefficient of every angular flux for an arbitrary comparison vector. -/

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

def orderVolume (Q T : Alt d 2) (j : ℕ) : ℝ :=
  (volume_polynomial_line Q T).choose.coeff j

theorem orderVolume_zero (Q T : Alt d 2) : orderVolume Q T 0 = liouville Q := by
  have h := (volume_polynomial_line Q T).choose_spec.2 0
  rw [zero_smul,add_zero] at h
  rw [orderVolume,coeff_zero_eq_eval_zero,h]

theorem probe_cap_order {a : ℝ} (ha : 0 < a) {j : ℕ} (hj : j < d) (Q T : Alt d 2) :
    (∑ i : Fin d, probeWeight a j i *
      (liouville Q - liouville (Q - positiveNode a i • T))) = -orderVolume Q (-T) (j + 1) := by
  let p := (volume_polynomial_line Q (-T)).choose
  obtain ⟨hp,h⟩ := (volume_polynomial_line Q (-T)).choose_spec
  have h₀ := h 0
  rw [zero_smul,add_zero] at h₀
  have h₁ (x : ℝ) : liouville (Q - x • T) = p.eval x := by
    rw [← h,smul_neg,sub_eq_add_neg]
  let c := fun k : ℕ => -p.coeff (k + 1)
  have he (x : ℝ) : p.eval 0 - p.eval x = ∑ k ∈ Finset.range d, x ^ (k + 1) * c k := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp) x,Finset.sum_range_succ',
      pow_zero,mul_one,coeff_zero_eq_eval_zero,add_comm _ (p.eval 0),
      sub_add_cancel_left,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold c
    rw [mul_neg,mul_comm]
  change liouville Q = p.eval 0 at h₀
  simp_rw [h₀,h₁,he]
  exact probe_sum ha c hj

private theorem order_polynomial (Q T : Alt d 2) (β : Alt d 1) (ξ : E →L[ℝ] ℝ) (Y : E) :
    (Polynomial.X * bendPolynomial Q T β ξ).derivative =
      Polynomial.C (β ![Y]) * (volume_polynomial_line Q T).choose +
        (Polynomial.X * bendPolynomial Q T β (ξ + capSlot Q Y)).derivative +
          Polynomial.X * (Polynomial.X * bendPolynomial Q T β (capSlot T Y)).derivative := by
  apply Polynomial.funext
  intro z
  have hq : ∀ v, Q ![Y,v] = -(-capSlot Q Y) v := by
    intro v
    change Q ![Y,v] = -(-Q ![Y,v])
    rw [neg_neg]
  have h := boundary_add (Q + z • T) (Q + z • T) β (-capSlot Q Y) (ξ + capSlot Q Y)
  simp only [boundaryFlux,sub_self,show -capSlot Q Y + (ξ + capSlot Q Y) = ξ by abel] at h
  simp only [eval_add,eval_mul,eval_C,eval_X,bendPolynomial_derivative,
    ← (volume_polynomial_line Q T).choose_spec.2]
  rw [h,cap_shifted Q T β _ Y hq]
  ring

theorem order_contraction (Q T : Alt d 2) (β : Alt d 1) (ξ : E →L[ℝ] ℝ) (Y : E) (j : ℕ) :
    ((j : ℝ) + 1) * bendCoeff Q T β ξ j =
      β ![Y] * orderVolume Q T j + ((j : ℝ) + 1) * bendCoeff Q T β (ξ + capSlot Q Y) j +
        (j : ℝ) * bendCoeff Q T β (capSlot T Y) (j - 1) := by
  have h := congrArg (fun p : Polynomial ℝ => p.coeff j) (order_polynomial Q T β ξ Y)
  simp only [coeff_add,coeff_C_mul,coeff_derivative,coeff_X_mul] at h
  unfold bendCoeff orderVolume
  cases j with
  | zero =>
    simp only [coeff_zero_eq_eval_zero,eval_mul,eval_X,zero_mul,add_zero] at h
    simpa [coeff_zero_eq_eval_zero] using h
  | succ j =>
    rw [coeff_X_mul,coeff_derivative,coeff_X_mul] at h
    push_cast at h ⊢
    linear_combination h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
