import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! The determinant open represents changes of frame of a finite free module. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

variable (R : Type) [CommRing R] (r : ℕ)

private abbrev FramePolynomials := MvPolynomial (Fin r × Fin r) R

private def genericFrame : Matrix (Fin r) (Fin r) (FramePolynomials R r) :=
  fun i j => MvPolynomial.X (i, j)

/-- The affine coordinate ring of the open of invertible square matrices. -/
abbrev actualAffineFrameRing :=
  Localization.Away (genericFrame R r).det

/-- The coordinate of an entry of the universal frame matrix. -/
def actualAffineFrameEntry (i j : Fin r) : actualAffineFrameRing R r :=
  algebraMap (FramePolynomials R r) (actualAffineFrameRing R r) (genericFrame R r i j)

variable {R r} {S : Type} [CommRing S] [Algebra R S]

private def matrixOfPoint (f : actualAffineFrameRing R r →ₐ[R] S) :
    Matrix (Fin r) (Fin r) S :=
  fun i j => f (actualAffineFrameEntry R r i j)

private theorem matrixOfPoint_det_isUnit (f : actualAffineFrameRing R r →ₐ[R] S) :
    IsUnit (matrixOfPoint f).det := by
  let a := f.comp (Algebra.algHom R
    (FramePolynomials R r) (actualAffineFrameRing R r))
  have hu : IsUnit (a (genericFrame R r).det) :=
    (IsLocalization.Away.algebraMap_isUnit
      (S := actualAffineFrameRing R r) (genericFrame R r).det).map f.toMonoidHom
  rw [a.map_det] at hu
  exact hu

private def pointOfMatrix (A : Matrix.GeneralLinearGroup (Fin r) S) :
    actualAffineFrameRing R r →ₐ[R] S := by
  let a : FramePolynomials R r →ₐ[R] S := MvPolynomial.aeval
    (fun ij : Fin r × Fin r => (A : Matrix (Fin r) (Fin r) S) ij.1 ij.2)
  refine IsLocalization.Away.liftAlgHom (genericFrame R r).det (f := a) ?_
  rw [a.map_det]
  have he : a.mapMatrix (genericFrame R r) = (A : Matrix (Fin r) (Fin r) S) := by
    ext i j
    exact MvPolynomial.aeval_X _ _
  rw [he]
  exact A.det.isUnit

private theorem pointOfMatrix_entry (A : Matrix.GeneralLinearGroup (Fin r) S) (i j : Fin r) :
    pointOfMatrix (R := R) A (actualAffineFrameEntry R r i j) = A.val i j := by
  simp [pointOfMatrix, actualAffineFrameEntry, genericFrame]

/-- The functor of invertible matrices on affine tests is represented by the
same determinant open over the original ring. -/
def actualAffineFrameMatrixPoints : (actualAffineFrameRing R r →ₐ[R] S) ≃
    Matrix.GeneralLinearGroup (Fin r) S where
  toFun f := Matrix.GeneralLinearGroup.mk'' (matrixOfPoint f) (matrixOfPoint_det_isUnit f)
  invFun := pointOfMatrix
  left_inv f := by
    apply Localization.algHom_ext (Submonoid.powers (genericFrame R r).det)
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    change pointOfMatrix (Matrix.GeneralLinearGroup.mk'' (matrixOfPoint f)
      (matrixOfPoint_det_isUnit f)) (actualAffineFrameEntry R r i j) = _
    rw [pointOfMatrix_entry]
    rfl
  right_inv A := by
    apply Matrix.GeneralLinearGroup.ext
    exact pointOfMatrix_entry A

/-- An affine scalar change acts on the represented matrix entry by entry. -/
theorem actualAffineFrameMatrixPoints_natural {T : Type} [CommRing T] [Algebra R T]
    (k : S →ₐ[R] T) (a : actualAffineFrameRing R r →ₐ[R] S) (i j : Fin r) :
    (actualAffineFrameMatrixPoints (k.comp a)).val i j =
      k ((actualAffineFrameMatrixPoints a).val i j) := rfl

variable (R r)

/-- The actual structural map of the affine frame scheme is smooth. -/
theorem actualAffineFrameScheme_smooth :
    Smooth (Spec.algebraMap R (actualAffineFrameRing R r)) := by
  let P := FramePolynomials R r
  let A := actualAffineFrameRing R r
  let j := Spec.algebraMap P A
  let q := Spec.algebraMap R P
  let : IsOpenImmersion j :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of P)
      (genericFrame R r).det
  have hp : RingHom.IsStandardSmooth (algebraMap R P) :=
    RingHom.isStandardSmooth_algebraMap.mpr (inferInstance : Algebra.IsStandardSmooth R P)
  let : Smooth q := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    hp.smooth
  have h : j ≫ q = Spec.algebraMap R A := by
    change Spec.map (CommRingCat.ofHom (algebraMap P A)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R P)) =
      Spec.map (CommRingCat.ofHom (algebraMap R A))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq R P A]
  exact h ▸ (inferInstance : Smooth (j ≫ q))

/-- The identity matrix gives an actual section over the original affine base. -/
theorem actualAffineFrameScheme_section :
    ∃ j : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (actualAffineFrameRing R r)),
      j ≫ Spec.algebraMap R (actualAffineFrameRing R r) = 𝟙 _ := by
  let I : Matrix.GeneralLinearGroup (Fin r) R := 1
  let f := (actualAffineFrameMatrixPoints (R := R)).symm I
  let j := Spec.homEquivAlgHom.symm f
  refine ⟨j.val, j.property.trans ?_⟩
  change Spec.map (CommRingCat.ofHom (algebraMap R R)) = _
  exact Spec.map_id (CommRingCat.of R)

variable {R r}

private def basisChangeEquiv {V : Type} [AddCommGroup V] [Module S V]
    (b : Module.Basis (Fin r) S V) : (V ≃ₗ[S] V) ≃ Module.Basis (Fin r) S V where
  toFun := b.map
  invFun c := b.equiv c (Equiv.refl _)
  left_inv e := b.ext' fun i => by simp
  right_inv c := by
    ext i
    simp

/-- Relative to any given basis, the points of the smooth affine scheme are
all bases of the same module. -/
def actualAffineFrameBasisPoints {V : Type} [AddCommGroup V] [Module S V]
    (b : Module.Basis (Fin r) S V) :
    (actualAffineFrameRing R r →ₐ[R] S) ≃ Module.Basis (Fin r) S V :=
  actualAffineFrameMatrixPoints.trans
    ((Matrix.GeneralLinearGroup.toLin' b).toEquiv.trans
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv S V).toEquiv.trans (basisChangeEquiv b)))

/-- The affine scheme points over the original base are actual ordered bases. -/
def actualAffineFrameSchemeBasisPoints {V : Type} [AddCommGroup V] [Module S V]
    (b : Module.Basis (Fin r) S V) :
    {a : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of (actualAffineFrameRing R r)) //
      a ≫ Spec.algebraMap R (actualAffineFrameRing R r) = Spec.algebraMap R S} ≃
      Module.Basis (Fin r) S V :=
  Spec.homEquivAlgHom.trans (actualAffineFrameBasisPoints b)

end WP.AlgebraicGeometry
