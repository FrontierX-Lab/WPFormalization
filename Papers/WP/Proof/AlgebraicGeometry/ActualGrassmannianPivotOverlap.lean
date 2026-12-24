import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! Changing the pivot block in an affine Grassmannian chart is a principal open condition. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] {r s : ℕ}

/-- Columns of the normalized quotient matrix on a second proposed coordinate basis. -/
def actualGrassmannianPivotMatrix (X : Matrix (Fin r) (Fin s) R)
    (pivot : Fin r → Fin r ⊕ Fin s) : Matrix (Fin r) (Fin r) R :=
  fun i j => Sum.elim (fun k => if i = k then 1 else 0) (X i) (pivot j)

theorem actualGrassmannianPivot_bijective_iff (X : Matrix (Fin r) (Fin s) R)
    (pivot : Fin r → Fin r ⊕ Fin s) :
    Function.Bijective (Matrix.toLin' (actualGrassmannianPivotMatrix X pivot)) ↔
      IsUnit (actualGrassmannianPivotMatrix X pivot).det := by
  let M := actualGrassmannianPivotMatrix X pivot
  let e := Matrix.toLinAlgEquiv' (R := R) (n := Fin r)
  change Function.Bijective (e M) ↔ IsUnit M.det
  rw [← M.isUnit_iff_isUnit_det, ← isUnit_map_iff e]
  constructor
  · intro h
    let u := LinearEquiv.ofBijective (e M) h
    exact ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv u, rfl⟩
  · rintro ⟨u, hu⟩
    rw [← hu]
    exact (LinearMap.GeneralLinearGroup.toLinearEquiv u).bijective

private abbrev Polynomials (R : Type) [CommRing R] (r s : ℕ) := MvPolynomial (Fin r × Fin s) R

private def pivotDet (R : Type) [CommRing R] (pivot : Fin r → Fin r ⊕ Fin s) :
    Polynomials R r s :=
  (actualGrassmannianPivotMatrix (fun i j => MvPolynomial.X (i, j)) pivot).det

/-- The overlap ring is the original chart ring localized at the other pivot minor. -/
abbrev actualGrassmannianPivotOverlapRing (R : Type) [CommRing R]
    (pivot : Fin r → Fin r ⊕ Fin s) := Localization.Away (pivotDet R pivot)

theorem actualGrassmannianPivotOverlap_isOpenImmersion (R : Type) [CommRing R]
    (pivot : Fin r → Fin r ⊕ Fin s) :
    IsOpenImmersion (Spec.algebraMap (Polynomials R r s)
      (actualGrassmannianPivotOverlapRing R pivot)) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := CommRingCat.of (Polynomials R r s)) (pivotDet R pivot)

theorem actualGrassmannianPivotOverlap_eval_det {S : Type} [CommRing S] [Algebra R S]
    (f : Polynomials R r s →ₐ[R] S) (pivot : Fin r → Fin r ⊕ Fin s) :
    f (pivotDet R pivot) =
      (actualGrassmannianPivotMatrix (fun i j => f (MvPolynomial.X (i, j))) pivot).det := by
  rw [pivotDet, f.map_det]
  apply congrArg Matrix.det
  ext i j
  change f (actualGrassmannianPivotMatrix (fun i j => MvPolynomial.X (i, j)) pivot i j) = _
  rcases h : pivot j with k | k
  · by_cases hi : i = k <;> simp [actualGrassmannianPivotMatrix, h, hi]
  · simp only [actualGrassmannianPivotMatrix, h, Sum.elim_inr]

end WP.AlgebraicGeometry
