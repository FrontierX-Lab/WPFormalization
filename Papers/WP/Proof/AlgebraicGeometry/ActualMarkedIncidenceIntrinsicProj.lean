import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricAlgebraGrading
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIncidenceProjTransition

/-! The actual incidence projectivization is the projective scheme of the intrinsic marking ideal dual. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 1024

open AlgebraicGeometry CategoryTheory WP.Geometry

namespace WP.AlgebraicGeometry

section SymmetricProj

variable (R M : Type) [CommRing R] [AddCommMonoid M] [Module R M]

local instance : GradedAlgebra (symmetricPresentationGrading R M) := symmetricPresentation_gradedAlgebra R M

/-- The projective scheme of the actual symmetric algebra of a given affine module. -/
def intrinsicSymmetricProj : Scheme :=
  Proj (symmetricPresentationGrading R M)

/-- The coefficient morphism of the actual intrinsic affine module projectivization. -/
def intrinsicSymmetricProj_toBase : intrinsicSymmetricProj R M ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (symmetricPresentationGrading R M) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (symmetricPresentationGrading R M 0)))

end SymmetricProj

namespace UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

local instance intrinsicProjOriginalRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

variable (S : Type) [CommRing S] [Algebra (OriginalRing u v) S] [Module.Flat (OriginalRing u v) S]

private abbrev M := Module.Dual S (extendedMarkedNodeIdeal u v S)
private abbrev G := symmetricPresentationGrading S (M u v S)
private abbrev H := extendedGradedIncidenceGrading u v S
private abbrev Q := ExtendedGradedIncidenceAlgebra u v S

local instance : GradedAlgebra (G u v S) := symmetricPresentation_gradedAlgebra S (M u v S)
local instance : GradedAlgebra (H u v S) := extendedGradedIncidenceQuotientGradedAlgebra u v S

/-- The actual extended incidence projectivization is the intrinsic projective scheme of
the true dual marking ideal, over the unchanged affine chart. -/
theorem actualMarkedIncidenceIntrinsicProj_exists :
    ∃ e : intrinsicSymmetricProj S (M u v S) ≅ extendedMarkedNodeIncidenceProj u v S,
      e.hom ≫ extendedMarkedNodeIncidenceProj_toBase u v S = intrinsicSymmetricProj_toBase S (M u v S) := by
  let f := symmetricPresentationEquiv S (M u v S)
  let g := markedNodeDualExtendedGradedIncidenceIso u v S
  let e := f.symm.trans g
  have h₁ : LinearMap.range (symmetricPresentationGenerator S (M u v S)) = G u v S 1 :=
    (symmetricPresentation_degreeOne S (M u v S)).symm
  have h₂ : LinearMap.range (g.toLinearMap.comp (SymmetricAlgebra.ι S (M u v S))) = H u v S 1 :=
    extendedIncidence_degreeOne_eq_intrinsicDualRange u v S
  have he (m : M u v S) : e (symmetricPresentationGenerator S (M u v S) m) =
      g (SymmetricAlgebra.ι S (M u v S) m) := by
    change g (f.symm (symmetricPresentationGenerator S (M u v S) m)) = _
    rw [← symmetricPresentationEquiv_ι, f.symm_apply_apply]
  have heₛ (m : M u v S) : e.symm (g (SymmetricAlgebra.ι S (M u v S) m)) =
      symmetricPresentationGenerator S (M u v S) m := by
    apply e.injective
    rw [e.apply_symm_apply, he]
  have hE₁ {x : SymmetricPresentation S (M u v S)} (hx : x ∈ G u v S 1) : e x ∈ H u v S 1 := by
    rw [← h₁] at hx
    rw [← h₂]
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, (he m).symm.trans (congrArg e hm)⟩
  have hE₂ {x : Q u v S} (hx : x ∈ H u v S 1) : e.symm x ∈ G u v S 1 := by
    rw [← h₂] at hx
    rw [← h₁]
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, (heₛ m).symm.trans (congrArg e.symm hm)⟩
  let I₁ := symmetricLinearityIdeal S (M u v S)
  let I₂ := extendedGradedIncidenceIdeal u v S
  have hVar₁ (i : M u v S) : Ideal.Quotient.mk I₁ (MvPolynomial.X i) ∈ G u v S 1 :=
    ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X S i, rfl⟩
  have hVar₂ (i : Fin 2) : Ideal.Quotient.mk I₂ (MvPolynomial.X i) ∈ H u v S 1 :=
    ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X S i, rfl⟩
  have hE (n : ℕ) (x : SymmetricPresentation S (M u v S)) :
      e x ∈ H u v S n ↔ x ∈ G u v S n := by
    constructor
    · intro hx
      have hh := polynomialQuotient_component_map I₂ I₁ e.symm.toAlgHom (fun i => hE₂ (hVar₂ i)) n (e x) hx
      change e.symm (e x) ∈ G u v S n at hh
      rwa [e.symm_apply_apply] at hh
    · exact polynomialQuotient_component_map I₁ I₂ e.toAlgHom (fun i => hE₁ (hVar₁ i)) n x
  let E := projectiveIsoOfDegreeAgreement e.toRingEquiv hE
  refine ⟨E, ?_⟩
  exact projectiveIsoOfDegreeAgreement_over e.toRingEquiv hE _ _ e.commutes

end UniversalSmoothing.NodeSectionExpansion
end WP.AlgebraicGeometry
