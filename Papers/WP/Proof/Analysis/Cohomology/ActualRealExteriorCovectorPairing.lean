import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! The genuine perfect pairing between the exterior algebra of real covectors
and actual real alternating forms in every degree. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.Geometry.Cohomology

variable {E : Type} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]

/-- The canonical finite-dimensional change of representation from exterior products
of real covectors to real alternating maps. -/
def actualRealExteriorCovectorPairing (n : ℕ) :
    (⋀[ℝ]^n (Module.Dual ℝ E)) ≃ₗ[ℝ] (E [⋀^Fin n]→ₗ[ℝ] ℝ) :=
  (LinearEquiv.ofBijective (exteriorPower.pairingDual ℝ E n)
    (exteriorPower.bijective_pairingDual ℝ E n)).trans exteriorPower.alternatingMapLinearEquiv.symm

/-- On true generators, the pairing reads the determinant of the matrix of covector values. -/
theorem actualRealExteriorCovectorPairing_ιMulti {n : ℕ}
    (f : Fin n → Module.Dual ℝ E) (v : Fin n → E) :
    actualRealExteriorCovectorPairing n (exteriorPower.ιMulti ℝ n f) v =
      (Matrix.of (fun i j => f j (v i))).det := by
  change exteriorPower.alternatingMapLinearEquiv.symm
    (exteriorPower.pairingDual ℝ E n (exteriorPower.ιMulti ℝ n f)) v = _
  rw [exteriorPower.alternatingMapLinearEquiv_symm_apply]
  exact exteriorPower.pairingDual_ιMulti_ιMulti f v

/-- Multiplication on the left by one real covector acts on the genuine exterior
generators by exactly the signed exterior differentiation shuffle. -/
theorem actualRealExteriorCovectorPairing_cons {n : ℕ}
    (ℓ : Module.Dual ℝ E) (f : Fin n → Module.Dual ℝ E) (v : Fin (n + 1) → E) :
    actualRealExteriorCovectorPairing (n + 1) (exteriorPower.ιMulti ℝ (n + 1) (Fin.cons ℓ f)) v =
      ∑ i : Fin (n + 1), (-1 : ℝ) ^ i.val * ℓ (v i) *
        actualRealExteriorCovectorPairing n (exteriorPower.ιMulti ℝ n f) (i.removeNth v) := by
  simp only [actualRealExteriorCovectorPairing_ιMulti]
  rw [Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro i _
  let entries : Fin (n + 1) → Module.Dual ℝ E := Fin.cons ℓ f
  have hMinor : (Matrix.of (fun k j : Fin (n + 1) => entries j (v k))).submatrix
      i.succAbove Fin.succ = Matrix.of (fun k j : Fin n => f j (v (i.succAbove k))) := by
    ext k j
    change entries (Fin.succ j) (v (i.succAbove k)) = f j (v (i.succAbove k))
    simp [entries]
  simp only [Matrix.of_apply, Fin.cons_zero, Fin.removeNth]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => (-1) ^ i.val * ℓ (v i) * M.det) hMinor

end WP.Geometry.Cohomology
