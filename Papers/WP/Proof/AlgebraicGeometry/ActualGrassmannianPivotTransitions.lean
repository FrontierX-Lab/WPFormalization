import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Pivot transitions for quotient modules over arbitrary test rings. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

variable {R S ι : Type} [CommRing R] [CommRing S] {r : ℕ}

/-- The specified columns of a quotient map, in their given order. -/
def actualPivotColumns (M : Matrix (Fin r) ι R) (p : Fin r → ι) : Matrix (Fin r) (Fin r) R :=
  fun i j => M i (p j)

/-- Write the entire quotient map in the basis given by its pivot columns. -/
def actualPivotTransition (M : Matrix (Fin r) ι R) (p : Fin r → ι) :=
  (actualPivotColumns M p)⁻¹ * M

private theorem columns_mul (A : Matrix (Fin r) (Fin r) R)
    (M : Matrix (Fin r) ι R) (p : Fin r → ι) :
    actualPivotColumns (A * M) p = A * actualPivotColumns M p := by
  ext i j
  simp only [actualPivotColumns, Matrix.mul_apply]

theorem actualPivotTransition_columns (M : Matrix (Fin r) ι R) (p : Fin r → ι)
    (hp : IsUnit (actualPivotColumns M p).det) :
    actualPivotColumns (actualPivotTransition M p) p = 1 := by
  rw [actualPivotTransition, columns_mul, Matrix.nonsing_inv_mul _ hp]

theorem actualPivotTransition_recover (M : Matrix (Fin r) ι R) (p : Fin r → ι)
    (hp : IsUnit (actualPivotColumns M p).det) :
    actualPivotColumns M p * actualPivotTransition M p = M :=
  Matrix.mul_nonsing_inv_cancel_left _ _ hp

/-- Changing pivots does not change the submodule represented by a chart point. -/
theorem actualPivotTransition_kernel [Fintype ι] [DecidableEq ι] (M : Matrix (Fin r) ι R)
    (p : Fin r → ι) (hp : IsUnit (actualPivotColumns M p).det) :
    (Matrix.toLin' (actualPivotTransition M p)).ker = (Matrix.toLin' M).ker := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    have he := congrArg (fun T : Matrix (Fin r) ι R => Matrix.toLin' T x)
      (actualPivotTransition_recover M p hp)
    rw [← he]
    exact (Matrix.toLin'_mul_apply _ _ _).trans (by rw [h, map_zero])
  · intro h
    rw [actualPivotTransition, Matrix.toLin'_mul_apply, h, map_zero]

/-- On a multiple intersection the second change of basis agrees with direct normalization. -/
theorem actualPivotTransition_cocycle (M : Matrix (Fin r) ι R) (p q : Fin r → ι)
    (hp : IsUnit (actualPivotColumns M p).det) (hq : IsUnit (actualPivotColumns M q).det) :
    IsUnit (actualPivotColumns (actualPivotTransition M p) q).det ∧
      actualPivotTransition (actualPivotTransition M p) q = actualPivotTransition M q := by
  let A := (actualPivotColumns M p)⁻¹
  have ha : IsUnit A.det := Matrix.isUnit_det_of_right_inverse
    (Matrix.nonsing_inv_mul _ hp)
  have hu : IsUnit (A * actualPivotColumns M q).det := by
    rw [Matrix.det_mul]
    exact ha.mul hq
  constructor
  · rw [actualPivotTransition, columns_mul]
    exact hu
  · unfold actualPivotTransition
    rw [columns_mul]
    change (A * actualPivotColumns M q)⁻¹ * (A * M) = actualPivotTransition M q
    have he : (A * actualPivotColumns M q) * actualPivotTransition M q = A * M := by
      rw [Matrix.mul_assoc, actualPivotTransition_recover M q hq]
    rw [← he, Matrix.nonsing_inv_mul_cancel_left _ _ hu]

/-- Normalization on a pivot open commutes with every change of coefficient ring. -/
theorem actualPivotTransition_map (f : R →+* S) (M : Matrix (Fin r) ι R)
    (p : Fin r → ι) (hp : IsUnit (actualPivotColumns M p).det) :
    (actualPivotTransition M p).map f = actualPivotTransition (M.map f) p := by
  have hu : IsUnit (actualPivotColumns (M.map f) p).det := by
    have h := hp.map f
    rw [RingHom.map_det] at h
    exact h
  have he : actualPivotColumns (M.map f) p * (actualPivotTransition M p).map f = M.map f := by
    have e := congrArg (fun T : Matrix (Fin r) ι R => T.map f)
      (actualPivotTransition_recover M p hp)
    have hcol : (actualPivotColumns M p).map f = actualPivotColumns (M.map f) p := rfl
    simpa only [Matrix.map_mul, hcol] using e
  unfold actualPivotTransition at he ⊢
  exact (Matrix.nonsing_inv_mul_cancel_left _ _ hu).symm.trans
    (congrArg (fun T => (actualPivotColumns (M.map f) p)⁻¹ * T) he)

end WP.AlgebraicGeometry
