import Papers.WP.Proof.AlgebraicGeometry.ProjectiveGradedBaseNaturality
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjScalarProper

/-! The coefficient change square for the actual incidence projectivizations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory WP.Geometry.NodeAlgebra
open scoped TensorProduct

universe w

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type w} [CommRing B] (u v : B)

local instance scalarSquareOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev G := gradedIncidenceGrading u v

local instance : CommRing (GradedIncidenceAlgebra u v) := Ideal.Quotient.commRing (gradedIncidenceIdeal u v)

variable (S : Type w) [CommRing S] [Algebra (A u v) S]

private abbrev H := extendedGradedIncidenceGrading u v S

private theorem degreeZero_comp : (mapGradedDegreeZero (gradedIncidenceAlgebraScalarChangeMap u v S)).comp
    (algebraMap (A u v) (G u v 0)) = (algebraMap S (H u v S 0)).comp (algebraMap (A u v) S) := by
  apply RingHom.ext
  intro a
  apply Subtype.ext
  change gradedIncidenceAlgebraScalarChange u v S
    ((1 : S) ⊗ₜ[A u v] Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.C a)) =
      Ideal.Quotient.mk (extendedGradedIncidenceIdeal u v S) (MvPolynomial.C (algebraMap (A u v) S a))
  rw [gradedIncidenceAlgebraScalarChange_tmul, one_smul]
  change Ideal.Quotient.mk (extendedGradedIncidenceIdeal u v S)
    (MvPolynomial.map (algebraMap (A u v) S) (MvPolynomial.C a)) = _
  rw [MvPolynomial.map_C]

/-- The changed Proj morphism lies over the original coefficient change map. -/
theorem extendedMarkedNodeIncidenceProj_scalar_square :
    extendedMarkedNodeIncidenceProj_toOriginal u v S ≫ markedNodeIncidenceProj_toOriginal u v =
      extendedMarkedNodeIncidenceProj_toBase u v S ≫ Spec.map (CommRingCat.ofHom (algebraMap (A u v) S)) := by
  unfold extendedMarkedNodeIncidenceProj_toOriginal
  change Proj.map (gradedIncidenceAlgebraScalarChangeMap u v S) _ ≫
      (Proj.toSpecZero (G u v) ≫ Spec.map (CommRingCat.ofHom (algebraMap (A u v) (G u v 0)))) =
    (Proj.toSpecZero (H u v S) ≫ Spec.map (CommRingCat.ofHom (algebraMap S (H u v S 0)))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (A u v) S))
  rw [← Category.assoc, proj_map_toSpecZero, Category.assoc, ← Spec.map_comp,
    Category.assoc, ← Spec.map_comp]
  exact congrArg (fun h : CommRingCat.of (A u v) ⟶ CommRingCat.of (H u v S 0) =>
    Proj.toSpecZero (H u v S) ≫ Spec.map h) (CommRingCat.hom_ext (degreeZero_comp u v S))

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
