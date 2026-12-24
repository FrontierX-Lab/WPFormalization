import Papers.WP.Proof.AlgebraicGeometry.ActualPencilInfinitesimalChanges

/-! Splitting the variation of a table after pulling back to a polynomial algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

variable (φ : R[X] →ₐ[R] B) (c : cycles R B)

private def power : ℕ → B
  | 0 => 0
  | n + 1 => φ X * power n + c.val (φ X) (φ (X ^ n))

def split : R[X] →ₗ[R] B :=
  Polynomial.lsum fun n => LinearMap.toSpanSingleton R B (power φ c n)

theorem split_pow (n : ℕ) : split φ c (X ^ n) = power φ c n := by
  rw [split, Polynomial.lsum_apply, ← one_mul (X ^ n : R[X]), ← map_one C,
    C_mul_X_pow_eq_monomial, sum_monomial_index]
  · exact one_smul R _
  · exact map_zero _

theorem split_one : split φ c 1 = 0 := by
  simpa only [pow_zero, power] using split_pow φ c 0

theorem split_X_mul (f : R[X]) :
    split φ c (X * f) = φ X * split φ c f + c.val (φ X) (φ f) := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [mul_add, map_add, ha, hb, map_add, map_add, map_add, mul_add, add_add_add_comm]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, mul_smul_comm,
      ← pow_succ', map_smul, map_smul, map_smul, map_smul, mul_smul_comm, ← smul_add,
      split_pow, split_pow, power]

theorem split_mul (f g : R[X]) :
    split φ c (f * g) =
      φ f * split φ c g + split φ c f * φ g + c.val (φ f) (φ g) := by
  have hs (a : B) : c.val 1 a = 0 := c.property.1 a
  induction f using Polynomial.induction_on with
  | C r =>
    rw [← Polynomial.smul_eq_C_mul, map_smul,
      show C r = r • (1 : R[X]) by rw [Polynomial.smul_eq_C_mul, mul_one],
      map_smul, map_one, map_smul, split_one, smul_zero, smul_mul_assoc, one_mul,
      LinearMap.map_smul, LinearMap.smul_apply, hs, smul_zero, zero_mul, add_zero, add_zero]
  | add f h hf hh =>
    simp only [add_mul, map_add, hf, hh, LinearMap.add_apply]
    abel
  | monomial n a ih =>
    rw [pow_succ', ← mul_assoc, mul_comm (C a), mul_assoc X, mul_assoc X, split_X_mul,
      split_X_mul, ih, map_mul φ (C a * X ^ n) g, map_mul φ X (C a * X ^ n),
      eq_sub_iff_add_eq.mpr (c.property.2.2 (φ X) (φ (C a * X ^ n)) (φ g))]
    ring

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
