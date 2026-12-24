import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Short Weierstrass coordinates over the original ring when two and three are units. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Completing the square and translating the first coordinate give the actual short
relation over the original base ring, using its inverses of two and three. -/
theorem exists_actualRelativeShortWeierstrassCoordinates
    (invTwo invThree : R) (hTwo : 2 * invTwo = 1) (hThree : 3 * invThree = 1)
    (c : Fin 5 → R) (x y : A)
    (hCubic : ∑ i, c i • (![1, x, y, x ^ 2, x * y] : Fin 5 → A) i = y ^ 2 - x ^ 3) :
    ∃ (u v d a b : R), 2 * u = c 4 ∧ 2 * v = c 2 ∧ 3 * d = c 3 + u ^ 2 ∧
      let X := x + algebraMap R A d
      let Y := y - algebraMap R A u * x - algebraMap R A v
      Y ^ 2 = X ^ 3 + algebraMap R A a * X + algebraMap R A b := by
  let u := invTwo * c 4
  let v := invTwo * c 2
  let Q := c 3 + u ^ 2
  let L := c 1 + 2 * u * v
  let C := c 0 + v ^ 2
  let d := invThree * Q
  have hu : 2 * u = c 4 := by
    dsimp only [u]
    rw [← mul_assoc, hTwo, one_mul]
  have hv : 2 * v = c 2 := by
    dsimp only [v]
    rw [← mul_assoc, hTwo, one_mul]
  have hd : 3 * d = Q := by
    dsimp only [d]
    rw [← mul_assoc, hThree, one_mul]
  let a := L - 3 * d ^ 2
  let b := C - L * d + 2 * d ^ 3
  refine ⟨u, v, d, a, b, hu, hv, hd, ?_⟩
  have h : algebraMap R A (c 0) + algebraMap R A (c 1) * x + algebraMap R A (c 2) * y +
      algebraMap R A (c 3) * x ^ 2 + algebraMap R A (c 4) * (x * y) = y ^ 2 - x ^ 3 := by
    simpa [Fin.sum_univ_succ, Algebra.smul_def, add_assoc] using hCubic
  have hSquare : (y - algebraMap R A u * x - algebraMap R A v) ^ 2 =
      x ^ 3 + algebraMap R A Q * x ^ 2 + algebraMap R A L * x + algebraMap R A C := by
    rw [← hu, ← hv] at h
    simp only [Q, L, C, map_add, map_mul, map_pow, map_ofNat] at h ⊢
    linear_combination -h
  dsimp only
  rw [hSquare, ← hd]
  simp only [a, b, map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

end WP.AlgebraicGeometry.MarkedCurves
