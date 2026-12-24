import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeNodalMarkNormalization
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeEtaleHypersurface
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Comparison of the actual binary affine equation to the original standard nodal family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential Module
open WP.Geometry.NodeAlgebra WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry

/-- The two numbered binary polynomial coordinates are the two original node variables in their prescribed order. -/
def relativeNodeOriginalPlaneEquiv (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R ≃ₐ[R] Polynomial (Polynomial R) :=
  (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)).trans
    ((MvPolynomial.finSuccEquiv R 1).trans (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv R (Fin 1))))

/-- Numbered coordinate zero is the original inner node coordinate. -/
theorem relativeNodeOriginalPlaneEquiv_X_zero (R : Type*) [CommRing R] :
    relativeNodeOriginalPlaneEquiv R (MvPolynomial.X (0 : Fin 2)) = innerX R := by
  unfold relativeNodeOriginalPlaneEquiv
  rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_left,
    AlgEquiv.trans_apply]
  change Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv R (Fin 1))
    (MvPolynomial.finSuccEquiv R 1 (MvPolynomial.X ((0 : Fin 1).succ))) = innerX R
  rw [MvPolynomial.finSuccEquiv_X_succ]
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toRingHom
      (Polynomial.C (MvPolynomial.X 0)) = Polynomial.C Polynomial.X
  rw [Polynomial.map_C]
  congr 1
  change MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 => (Polynomial.X : Polynomial R)) (MvPolynomial.X 0) = _
  rw [MvPolynomial.eval₂_X]

/-- Numbered coordinate one is the original outer node coordinate. -/
theorem relativeNodeOriginalPlaneEquiv_X_one (R : Type*) [CommRing R] :
    relativeNodeOriginalPlaneEquiv R (MvPolynomial.X (1 : Fin 2)) = outerY R := by
  unfold relativeNodeOriginalPlaneEquiv
  rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_right,
    AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero]
  exact Polynomial.map_X _

/-- The binary quotient is the original standard relative nodal coordinate ring, with exactly the same base parameter. -/
def relativeNodeOriginalAffineEquationEquiv (R : Type*) [CommRing R] (h : R) :
    (MvPolynomial (Fin 2) R ⧸
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C h}) ≃ₐ[R] NodeTensor.CoordinateRing R h := by
  apply Ideal.quotientEquivAlg _ _ (relativeNodeOriginalPlaneEquiv R)
  unfold NodeTensor.equationIdeal NodeTensor.equation
  rw [Ideal.map_span, Set.image_singleton, map_sub, map_mul]
  change Ideal.span {innerX R * outerY R - Polynomial.C (Polynomial.C h)} =
    Ideal.span {relativeNodeOriginalPlaneEquiv R (MvPolynomial.X 0) *
      relativeNodeOriginalPlaneEquiv R (MvPolynomial.X 1) - relativeNodeOriginalPlaneEquiv R (MvPolynomial.C h)}
  rw [relativeNodeOriginalPlaneEquiv_X_zero, relativeNodeOriginalPlaneEquiv_X_one]
  have hC : relativeNodeOriginalPlaneEquiv R (MvPolynomial.C h) = Polynomial.C (Polynomial.C h) :=
    (relativeNodeOriginalPlaneEquiv R).commutes h
  rw [hC]

/-- The actual coordinate quotient and its literal nodal chart define an étale morphism to the original relative affine node over the original coefficient scheme. -/
theorem relativeNodeHypersurface_hasOriginalEtaleChart {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.Smooth R A] (coord : Fin 2 → A) (b : Basis (Fin 2) A Ω[A⁄R])
    (hb : ∀ i, b i = KaehlerDifferential.D R A (coord i)) (h : R) :
    let J : Ideal A := Ideal.span {coord 0 * coord 1 - algebraMap R A h}
    ∃ c : Spec (CommRingCat.of (A ⧸ J)) ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing R h)),
      Etale c ∧ c ≫ relativeAffineNodeProjection h =
        Spec.map (CommRingCat.ofHom (algebraMap R (A ⧸ J))) := by
  intro J
  obtain ⟨f, hEt, _⟩ := relativeNodeEtaleHypersurface_of_basis coord b hb h
  let e := relativeNodeOriginalAffineEquationEquiv R h
  let φ := f.comp e.symm.toAlgHom
  let : CommRing (NodeTensor.CoordinateRing R h) := Ideal.Quotient.commRing (NodeTensor.equationIdeal R h)
  let : CommRing (A ⧸ J) := Ideal.Quotient.commRing J
  let φc : CommRingCat.of (NodeTensor.CoordinateRing R h) ⟶ CommRingCat.of (A ⧸ J) :=
    CommRingCat.ofHom φ.toRingHom
  let c := Spec.map φc
  have hφ : φ.toRingHom.Etale := by
    exact RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective e.symm.bijective) hEt
  refine ⟨c, HasRingHomProperty.Spec_iff.mpr hφ, ?_⟩
  change Spec.map φc ≫
    Spec.map (CommRingCat.ofHom (NodeTensor.coefficientHom h)) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext r
  exact φ.commutes r

end WP.AlgebraicGeometry
