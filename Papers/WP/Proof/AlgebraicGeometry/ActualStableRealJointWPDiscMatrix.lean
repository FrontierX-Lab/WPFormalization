import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDiscAutomorphism
import Papers.WP.Proof.Geometry.HyperbolicCayleyAxis
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Each rotation of Cayley coordinates is represented by an actual determinant-one matrix. -/

noncomputable section
set_option autoImplicit false

open Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Disc

open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicArea
open scoped MatrixGroups UpperHalfPlane Manifold
local notation "i₀" => UpperHalfPlane.I

open Complex

theorem matrix_rotation {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ A : SL(2, ℝ), ∀ z : ℍ, cayley (A • z) = cayley z * c := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < 2 by decide)
  have h : normSq u = 1 := by rw [← Complex.sq_norm, ← norm_pow, hu, hc]
  have hsum : u.re * u.re + u.im * u.im = 1 := by simpa only [normSq_apply] using h
  let A : SL(2, ℝ) := ⟨!![u.re, u.im; -u.im, u.re], by
    rw [Matrix.det_fin_two]
    change u.re * u.re - u.im * -u.im = 1
    rw [mul_neg, sub_neg_eq_add, hsum]⟩
  let a := (u.re : ℂ)
  let b := (u.im : ℂ)
  have huv : (a + I * b) * (a - I * b) = 1 := by
    rw [← sq_sub_sq, mul_pow, Complex.I_sq]
    have ht : a * a + b * b = 1 := by unfold a b; exact_mod_cast hsum
    linear_combination ht
  have hc' : (a + I * b) / (a - I * b) = c := by
    have hv : a - I * b ≠ 0 := right_ne_zero_of_mul_eq_one huv
    rw [div_eq_iff hv, ← hu]
    have he : a + I * b = u := by rw [mul_comm I]; exact re_add_im u
    rw [he] at huv ⊢
    rw [sq, mul_assoc, huv, mul_one]
  refine ⟨A, fun z => ?_⟩
  rw [cayley_smul, ← hc', cayley, ← mul_div_mul_comm]
  change ((a - I * ↑(-u.im)) * z + (b - I * a)) /
    ((a + I * ↑(-u.im)) * z + (b + I * a)) = _
  rw [Complex.ofReal_neg]
  change ((a - I * -b) * z + (b - I * a)) / ((a + I * -b) * z + (b + I * a)) = _
  congr 1 <;> ring_nf <;> rw [Complex.I_sq] <;> ring

end Physical.Disc
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
