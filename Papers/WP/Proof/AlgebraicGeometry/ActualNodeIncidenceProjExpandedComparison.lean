import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedEtaleNodeExpansion
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjScalarSquare

/-! The natural comparison into the original expanded scheme under affine coefficient change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

local instance expandedComparisonOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v

variable (S : Type) [CommRing S] [Algebra (A u v) S]

private abbrev coefficientSchemeMap := Spec.map (CommRingCat.ofHom (algebraMap (A u v) S))

private theorem comparison_over_base :
    (extendedMarkedNodeIncidenceProj_toOriginal u v S ≫ (expandedIncidenceProjIso u v).inv) ≫ contraction u v =
      extendedMarkedNodeIncidenceProj_toBase u v S ≫ coefficientSchemeMap u v S := by
  rw [Category.assoc, ← expandedIncidenceProjIso_toOriginal u v, Iso.inv_hom_id_assoc,
    extendedMarkedNodeIncidenceProj_scalar_square]

/-- The changed coefficient projectivization maps canonically to the actual expanded pullback. -/
def extendedMarkedNodeIncidenceProj_toExpanded :
    extendedMarkedNodeIncidenceProj u v S ⟶ expandedEtaleChart u v (coefficientSchemeMap u v S) :=
  pullback.lift (extendedMarkedNodeIncidenceProj_toOriginal u v S ≫ (expandedIncidenceProjIso u v).inv)
    (extendedMarkedNodeIncidenceProj_toBase u v S) (comparison_over_base u v S)

/-- The comparison restricts to the original glued expansion through its actual incidence isomorphism. -/
theorem extendedMarkedNodeIncidenceProj_toExpanded_fst :
    extendedMarkedNodeIncidenceProj_toExpanded u v S ≫ pullback.fst (contraction u v) (coefficientSchemeMap u v S) =
      extendedMarkedNodeIncidenceProj_toOriginal u v S ≫ (expandedIncidenceProjIso u v).inv :=
  pullback.lift_fst _ _ _

/-- On the changed scalar base the comparison is the actual projective structure map. -/
theorem extendedMarkedNodeIncidenceProj_toExpanded_snd :
    extendedMarkedNodeIncidenceProj_toExpanded u v S ≫ expandedEtaleChart_toOriginal u v (coefficientSchemeMap u v S) =
      extendedMarkedNodeIncidenceProj_toBase u v S :=
  pullback.lift_snd _ _ _

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
