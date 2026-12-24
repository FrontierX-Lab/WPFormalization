import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveScheme

/-! The actual weighted coordinate substitution on the original homogeneous Weierstrass equation. -/

noncomputable section
set_option autoImplicit false

open MvPolynomial
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R : Type*} [CommRing R]

private def formFactor (u : Rˣ) : R := (↑u⁻¹ : R) ^ 3

private def coordinateFactor (u : Rˣ) : Fin 3 → R := ![(↑u⁻¹ : R), 1, formFactor u]

/-- The weighted rescaling in homogeneous coordinates with `Y` fixed. -/
def ambientRescale (u : Rˣ) : Ambient R →+* Ambient R :=
  eval₂Hom C (fun i => C (coordinateFactor u i) * X i)

@[simp] theorem ambientRescale_C (u : Rˣ) (a : R) : ambientRescale u (C a) = C a := eval₂Hom_C _ _ _

@[simp] theorem ambientRescale_X (u : Rˣ) (i : Fin 3) :
    ambientRescale u (X i) = C (coordinateFactor u i) * X i := eval₂Hom_X' _ _ _

private theorem ambientRescale_X₀ (u : Rˣ) :
    ambientRescale u (X 0) = C (↑u⁻¹ : R) * X 0 := ambientRescale_X u 0

private theorem ambientRescale_X₁ (u : Rˣ) : ambientRescale u (X 1) = X 1 := by
  rw [ambientRescale_X]
  change C (1 : R) * X 1 = X 1
  rw [map_one, one_mul]

private theorem ambientRescale_X₂ (u : Rˣ) :
    ambientRescale u (X 2) = C (formFactor u) * X 2 := ambientRescale_X u 2

/-- The substitution multiplies the same homogeneous cubic by the inverse-unit cube. -/
theorem ambientRescale_equation (u : Rˣ) (A B : R) :
    ambientRescale u (equation R ((u : R) ^ 4 * A) ((u : R) ^ 6 * B)) =
      C (formFactor u) * equation R A B := by
  let U : Ambient R := C (u : R)
  let V : Ambient R := C (↑u⁻¹ : R)
  have hUnit : U * V = 1 := by
    change C (u : R) * C (↑u⁻¹ : R) = 1
    rw [← map_mul, u.mul_inv, map_one]
  have hFourth : U ^ 4 * V ^ 7 = V ^ 3 := by
    calc
      _ = (U * V) ^ 4 * V ^ 3 := by ring
      _ = V ^ 3 := by rw [hUnit, one_pow, one_mul]
  have hSixth : U ^ 6 * V ^ 9 = V ^ 3 := by
    calc
      _ = (U * V) ^ 6 * V ^ 3 := by ring
      _ = V ^ 3 := by rw [hUnit, one_pow, one_mul]
  calc
    ambientRescale u (equation R ((u : R) ^ 4 * A) ((u : R) ^ 6 * B)) =
        V ^ 3 * (X 1 ^ 2 * X 2 - X 0 ^ 3) -
          (U ^ 4 * V ^ 7) * C A * X 0 * X 2 ^ 2 -
          (U ^ 6 * V ^ 9) * C B * X 2 ^ 3 := by
      simp only [equation, map_sub, map_mul, map_pow, ambientRescale_C, ambientRescale_X₀,
        ambientRescale_X₁, ambientRescale_X₂, formFactor]
      dsimp only [U, V]
      ring
    _ = C (formFactor u) * equation R A B := by
      rw [hFourth, hSixth]
      simp only [V, formFactor, map_pow, equation]
      ring

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
