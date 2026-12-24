import Papers.WP.Proof.AlgebraicGeometry.ActualNodalTwoAttachmentSectionPinchGround

/-! The actual common point of the pinching reads the original constant on the
contracted normalization component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    [IsReduced X] [IsNoetherian X] [LocallyOfFiniteType q] (U : X.Opens)

private abbrev ν := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev i := actualNodalSingularι q
private abbrev a := pullback.fst (ν (X := X)) (i q)
private abbrev b := pullback.snd (ν (X := X)) (i q)
private abbrev normalized : CommRingCat := Γ(_, (ν (X := X)) ⁻¹ᵁ U)
private abbrev singular : CommRingCat := Γ(_, (i q) ⁻¹ᵁ U)
private abbrev branches : CommRingCat := Γ(_, (a q ≫ ν (X := X)) ⁻¹ᵁ U)
private abbrev restrictBranch :=
  (a q).appLE ((ν (X := X)) ⁻¹ᵁ U) ((a q ≫ ν (X := X)) ⁻¹ᵁ U) le_rfl
private abbrev restrictOrigin := (b q).appLE ((i q) ⁻¹ᵁ U)
  ((a q ≫ ν (X := X)) ⁻¹ᵁ U) (by rw [pullback.condition]; exact le_rfl)

variable {B : Type} [CommRing B] [Algebra K B] (f g : B →ₐ[K] K)
    (N : normalized U ≃+* K × B) (D : singular q U ≃+* K × K)
    (E : branches q U ≃+* (K × K) × (K × K))
    (hN : ∀ r, E (restrictBranch q U r) =
      (((N r).1, f (N r).2), ((N r).1, g (N r).2)))
    (hD : ∀ r, E (restrictOrigin q U r) = (((D r).1, (D r).1), ((D r).2, (D r).2)))

/-- Evaluation at the common original retained point equals the actual exceptional constant. -/
theorem actualNodalTwoAttachmentSectionPinch_commonResidue (h : AtWorstNodal q) (r : Γ(X, U)) :
    f ((actualNodalTwoAttachmentSectionPinch q U f g N D E hN hD h r).val) =
      (N ((ν (X := X)).app U r)).1 := by
  rw [actualNodalTwoAttachmentSectionPinch_val]
  have he := congrArg E
    (ConcreteCategory.congr_hom (actualNodalNormalizedConductor_sectionPullback q h U).w r)
  change E (restrictBranch q U ((ν (X := X)).app U r)) =
    E (restrictOrigin q U ((i q).app U r)) at he
  rw [hN, hD] at he
  exact (congrArg (fun x => x.1.2) he).trans (congrArg (fun x => x.1.1) he).symm

end WP.AlgebraicGeometry.MarkedCurves
