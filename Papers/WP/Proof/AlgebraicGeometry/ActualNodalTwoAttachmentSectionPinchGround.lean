import Papers.WP.Proof.AlgebraicGeometry.ActualNodalTwoAttachmentSectionPinch
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionFieldChange

/-! The original pinching ring identification records the actual ground algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    [IsReduced X] [IsNoetherian X] [LocallyOfFiniteType q] (U : X.Opens)

private abbrev ν := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev i := actualNodalSingularι q
private abbrev a := pullback.fst (ν (X := X)) (i q)
private abbrev b := pullback.snd (ν (X := X)) (i q)
private abbrev square := pullback.condition (f := ν (X := X)) (g := i q)
private abbrev normalized : CommRingCat := Γ(_, (ν (X := X)) ⁻¹ᵁ U)
private abbrev singular : CommRingCat := Γ(_, (i q) ⁻¹ᵁ U)
private abbrev branches : CommRingCat := Γ(_, (a q ≫ ν (X := X)) ⁻¹ᵁ U)
private abbrev restrictBranch :=
  (a q).appLE ((ν (X := X)) ⁻¹ᵁ U) ((a q ≫ ν (X := X)) ⁻¹ᵁ U) le_rfl
private abbrev restrictOrigin := (b q).appLE ((i q) ⁻¹ᵁ U) ((a q ≫ ν (X := X)) ⁻¹ᵁ U)
  (by rw [square q]; exact le_rfl)

variable {B : Type} [CommRing B] [Algebra K B] (f g : B →ₐ[K] K)
    (N : normalized U ≃+* K × B) (D : singular q U ≃+* K × K)
    (E : branches q U ≃+* (K × K) × (K × K))
    (hN : ∀ r, E (restrictBranch q U r) =
      (((N r).1, f (N r).2), ((N r).1, g (N r).2)))
    (hD : ∀ r, E (restrictOrigin q U r) = (((D r).1, (D r).1), ((D r).2, (D r).2)))

include hN hD

/-- The actual ring equivalence is restriction to the retained normalization sections. -/
theorem actualNodalTwoAttachmentSectionPinch_val (h : AtWorstNodal q) (r : Γ(X, U)) :
    (actualNodalTwoAttachmentSectionPinch q U f g N D E hN hD h r).val =
      (N ((ν (X := X)).app U r)).2 := rfl

/-- The original pinching isomorphism is over the given field whenever the actual normalized
restriction reads the original field constants on the retained open. -/
def actualNodalTwoAttachmentSectionPinchGround (h : AtWorstNodal q)
    (hGround : ∀ k : K, (N ((ν (X := X)).app U (openGroundConstants q U k))).2 = algebraMap K B k) :
    let _ : Algebra K Γ(X, U) := (openGroundConstants q U).hom.toAlgebra
    Γ(X, U) ≃ₐ[K] f.equalizer g := by
  let _ : Algebra K Γ(X, U) := (openGroundConstants q U).hom.toAlgebra
  exact AlgEquiv.ofRingEquiv (f := actualNodalTwoAttachmentSectionPinch q U f g N D E hN hD h)
    fun k => Subtype.ext (hGround k)

end WP.AlgebraicGeometry.MarkedCurves
