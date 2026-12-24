import Papers.WP.Proof.AlgebraicGeometry.ActualGrassmannianOverlapEquivalence
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-! The two actual localized coordinate rings on a Grassmannian overlap are isomorphic. -/

noncomputable section
set_option autoImplicit false

open MvPolynomial

namespace WP.AlgebraicGeometry

variable {R S T ι : Type} [CommRing R] [CommRing S] [CommRing T] {r s : ℕ}

private abbrev Chart (R : Type) [CommRing R] (r s : ℕ) := MvPolynomial (Fin r × Fin s) R

private def minor (R : Type) [CommRing R] (e f : (Fin r ⊕ Fin s) ≃ ι) : Chart R r s :=
  (actualPivotColumns (actualPivotChartMatrix e (fun i j => X (i, j)))
    (fun j => f (.inl j))).det

/-- Localize the first chart at the determinant of the second block of columns. -/
abbrev actualPivotCoordinateOverlap (R : Type) [CommRing R] (e f : (Fin r ⊕ Fin s) ≃ ι) :=
  Localization.Away (minor R e f)

private theorem eval_minor [Algebra R S] (e f : (Fin r ⊕ Fin s) ≃ ι)
    (φ : Chart R r s →ₐ[R] S) :
    φ (minor R e f) =
      (actualPivotColumns (actualPivotChartMatrix e (fun i j => φ (X (i, j))))
        (fun j => f (.inl j))).det := by
  rw [minor, φ.map_det]
  apply congrArg Matrix.det
  ext i j
  cases hj : e.symm (f (.inl j)) with
  | inl k =>
    by_cases h : i = k <;> simp [actualPivotColumns, actualPivotChartMatrix, hj, h]
  | inr k =>
    simp [actualPivotColumns, actualPivotChartMatrix, hj]

private def point [Algebra R S] (e f : (Fin r ⊕ Fin s) ≃ ι)
    (φ : actualPivotCoordinateOverlap R e f →ₐ[R] S) :
    actualPivotChartIntersection S e f := by
  let u := Algebra.algHom R (Chart R r s) (actualPivotCoordinateOverlap R e f)
  refine ⟨fun i j => (φ.comp u) (X (i, j)), ?_⟩
  rw [← eval_minor e f (φ.comp u)]
  exact (IsLocalization.Away.algebraMap_isUnit (minor R e f)).map φ

private def liftPoint [Algebra R S] (e f : (Fin r ⊕ Fin s) ≃ ι)
    (A : actualPivotChartIntersection S e f) :
    actualPivotCoordinateOverlap R e f →ₐ[R] S := by
  let φ : Chart R r s →ₐ[R] S := aeval (fun ij => A.val ij.1 ij.2)
  have h : IsUnit (φ (minor R e f)) := by
    rw [eval_minor e f φ]
    simpa only [φ, aeval_X] using A.property
  exact IsLocalization.Away.liftAlgHom (minor R e f) h

/-- The localized ring represents the test coordinates in which both minors are units. -/
def actualPivotCoordinateOverlapPoints (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (e f : (Fin r ⊕ Fin s) ≃ ι) :
    (actualPivotCoordinateOverlap R e f →ₐ[R] S) ≃ actualPivotChartIntersection S e f where
  toFun := point e f
  invFun := liftPoint e f
  left_inv φ := by
    apply IsLocalization.algHom_ext (Submonoid.powers (minor R e f))
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    change liftPoint e f (point e f φ)
      (algebraMap (Chart R r s) _ (X (i, j))) = (point e f φ).val i j
    unfold liftPoint
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact MvPolynomial.aeval_X _ _
  right_inv A := by
    apply Subtype.ext
    ext i j
    change (liftPoint (R := R) e f A) (algebraMap (Chart R r s) _ (X (i, j))) = A.val i j
    unfold liftPoint
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact MvPolynomial.aeval_X _ _

private def changeChart (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (e f : (Fin r ⊕ Fin s) ≃ ι) :
    (actualPivotCoordinateOverlap R e f →ₐ[R] S) ≃
      (actualPivotCoordinateOverlap R f e →ₐ[R] S) :=
  (actualPivotCoordinateOverlapPoints R S e f).trans
    ((actualPivotChartOverlapEquiv S e f).trans (actualPivotCoordinateOverlapPoints R S f e).symm)

private theorem change_comp [Algebra R S] [Algebra R T] (e f : (Fin r ⊕ Fin s) ≃ ι)
    (p : actualPivotCoordinateOverlap R e f →ₐ[R] S) (q : S →ₐ[R] T) :
    changeChart R T e f (q.comp p) = q.comp (changeChart R S e f p) := by
  apply (actualPivotCoordinateOverlapPoints R T f e).injective
  apply Subtype.ext
  have hw := actualPivotChartOverlapEquiv_baseChange q.toRingHom e f
    (point e f p) (point e f (q.comp p)) rfl
  let v := changeChart R S e f p
  have hv : (actualPivotCoordinateOverlapPoints R T f e (q.comp v)).val =
      (actualPivotCoordinateOverlapPoints R S f e v).val.map q.toRingHom := rfl
  rw [hv]
  simp only [v, changeChart, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact hw.symm

private def transition (R : Type) [CommRing R] (e f : (Fin r ⊕ Fin s) ≃ ι) :
    actualPivotCoordinateOverlap R f e →ₐ[R] actualPivotCoordinateOverlap R e f :=
  changeChart R _ e f (AlgHom.id R _)

private theorem transition_inv (R : Type) [CommRing R] (e f : (Fin r ⊕ Fin s) ≃ ι) :
    (transition R f e).comp (transition R e f) = AlgHom.id R _ := by
  let u := transition R f e
  have h := change_comp e f (AlgHom.id R (actualPivotCoordinateOverlap R e f)) u
  rw [AlgHom.comp_id] at h
  refine h.symm.trans ?_
  exact (changeChart R _ e f).apply_symm_apply (AlgHom.id R _)

/-- The actual algebra isomorphism for gluing the corresponding open affine schemes. -/
def actualPivotCoordinateOverlapIso (R : Type) [CommRing R] (e f : (Fin r ⊕ Fin s) ≃ ι) :
    actualPivotCoordinateOverlap R f e ≃ₐ[R] actualPivotCoordinateOverlap R e f :=
  AlgEquiv.ofAlgHom (transition R e f) (transition R f e)
    (transition_inv R f e) (transition_inv R e f)

end WP.AlgebraicGeometry
