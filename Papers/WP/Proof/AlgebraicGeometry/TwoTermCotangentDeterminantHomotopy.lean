import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-! The determinant comparison of a rank-one to rank-two cotangent
complex is invariant under a chain homotopy of the given frames. -/

noncomputable section
set_option autoImplicit false

open Matrix

namespace WP.AlgebraicGeometry

variable {A : Type*} [CommRing A]

/-- A homotopy adds the rank-one matrix formed by the differential
column and the homotopy row to the map on the ambient forms. The same
homotopy changes the conormal scalar by the corresponding dot product. -/
theorem cotangentDeterminant_rankOne_update
    (N : Matrix (Fin 2) (Fin 2) A) (v w h : Fin 2 → A) (b : A)
    (hN : N.mulVec v = b • w) :
    b * (N + Matrix.vecMulVec w h).det =
      (b + h ⬝ᵥ v) * N.det := by
  have hx := congrFun hN 0
  have hy := congrFun hN 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hx hy
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.vecMulVec_apply, dotProduct,
    Fin.sum_univ_two]
  linear_combination (h 1 * N 1 0 - h 0 * N 1 1) * hx +
    (h 0 * N 0 1 - h 1 * N 0 0) * hy

/-- Invertible conormal scalars give the same determinant-line multiplier
for the two homotopic frame maps. -/
theorem cotangentDeterminant_frameHomotopy
    (N : Matrix (Fin 2) (Fin 2) A) (v w h : Fin 2 → A) (a b : Aˣ)
    (hN : N.mulVec v = (b : A) • w) (ha : (a : A) = (b : A) + h ⬝ᵥ v) :
    (N + Matrix.vecMulVec w h).det * (↑a⁻¹ : A) = N.det * (↑b⁻¹ : A) := by
  have hdet := cotangentDeterminant_rankOne_update N v w h (b : A) hN
  rw [← ha] at hdet
  calc
    _ = ((b : A) * (N + Matrix.vecMulVec w h).det) *
        ((↑a⁻¹ : A) * (↑b⁻¹ : A)) := by
      calc
        _ = ((N + Matrix.vecMulVec w h).det * (↑a⁻¹ : A)) * ((b : A) * (↑b⁻¹ : A)) := by simp
        _ = _ := by ac_rfl
    _ = ((a : A) * N.det) * ((↑a⁻¹ : A) * (↑b⁻¹ : A)) := by rw [hdet]
    _ = ((a : A) * (↑a⁻¹ : A)) * (N.det * (↑b⁻¹ : A)) := by ac_rfl
    _ = _ := by simp

end WP.AlgebraicGeometry
