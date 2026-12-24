import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIncidenceGradedTransition
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveGradedTransitionIso
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjScalarProper

/-! Two actual étale incidence presentations of the same marked ideal agree as projective schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory WP.Geometry

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u₁ v₁ u₂ v₂ : B)

local instance projectiveTransitionOriginalRings (u v : B) : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

variable (S : Type) [CommRing S] [Algebra (OriginalRing u₁ v₁) S] [Algebra (OriginalRing u₂ v₂) S]
  [Module.Flat (OriginalRing u₁ v₁) S] [Module.Flat (OriginalRing u₂ v₂) S]

local instance transitionExtendedGradings (u v : B) [Algebra (OriginalRing u v) S] :
    GradedAlgebra (extendedGradedIncidenceGrading u v S) :=
  extendedGradedIncidenceQuotientGradedAlgebra u v S

/-- The two actual projective marked-node charts have an isomorphism over their common
affine base when their marked ideals are the same original ideal there. -/
theorem actualMarkedIncidenceProjTransition_exists
    (h : extendedMarkedNodeIdeal u₁ v₁ S = extendedMarkedNodeIdeal u₂ v₂ S) :
    ∃ e : extendedMarkedNodeIncidenceProj u₁ v₁ S ≅ extendedMarkedNodeIncidenceProj u₂ v₂ S,
      e.hom ≫ extendedMarkedNodeIncidenceProj_toBase u₂ v₂ S =
        extendedMarkedNodeIncidenceProj_toBase u₁ v₁ S := by
  obtain ⟨e, hE, _⟩ := actualMarkedIncidenceTransition_of_ideal_eq u₁ v₁ u₂ v₂ S h
  let G := extendedGradedIncidenceGrading u₁ v₁ S
  let H := extendedGradedIncidenceGrading u₂ v₂ S
  let E := projectiveIsoOfDegreeAgreement e.toRingEquiv hE
  refine ⟨E, ?_⟩
  change E.hom ≫ (Proj.toSpecZero H ≫ Spec.map (CommRingCat.ofHom (algebraMap S (H 0)))) =
    Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (algebraMap S (G 0)))
  apply projectiveIsoOfDegreeAgreement_over e.toRingEquiv hE
  exact e.commutes

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
