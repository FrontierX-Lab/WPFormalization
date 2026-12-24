import Papers.WP.Proof.AlgebraicGeometry.ActualAcyclicUnionFibre

/-! Vanishing of native first cohomology for a pair of open charts over an affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

variable {X Y U V D : Scheme.{0}} {R M : Type} [CommRing R] [CommRing M]

open WP.Geometry.RelativeP1

local notation "J" => Spec (CommRingCat.of (LaurentPolynomial R))
local notation "P" => Spec (CommRingCat.of (Polynomial R))

theorem overlap_section (f : J ⟶ U) (i : U ⟶ P) (b : Bool)
    (he : f ≫ i = overlapMorphism R b) (z : Polynomial R) :
    (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial R))).hom
      (f.appTop (i.appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv z))) =
        overlapRingMap R b z := by
  let E := Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))
  let L := Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial R))
  have hs : (f ≫ i).appTop ≫ L.hom = E.hom ≫ CommRingCat.ofHom (overlapRingMap R b) := by
    rw [he]
    exact Scheme.ΓSpecIso_naturality _
  have hn := ConcreteCategory.congr_hom hs (E.inv z)
  change L.hom ((f ≫ i).appTop (E.inv z)) =
    (CommRingCat.ofHom (overlapRingMap R b)) (E.hom (E.inv z)) at hn
  rw [Iso.inv_hom_id_apply] at hn
  exact hn

/-- Two maps restricting to opposite Laurent coordinates already imply surjectivity
of the section difference, even when the two chart domains are not affine. -/
theorem laurent_difference (f : J ⟶ U) (g : J ⟶ V) (i : U ⟶ P) (j : V ⟶ P)
    (hi : f ≫ i = overlapMorphism R false) (hj : g ≫ j = overlapMorphism R true) :
    TopDifference f g := by
  intro z
  let E := Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))
  let L := Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial R))
  obtain ⟨a, b, he⟩ := exists_laurent_difference (L.hom z)
  refine ⟨i.appTop (E.inv a), j.appTop (E.inv b), ?_⟩
  apply L.commRingCatIsoToRingEquiv.injective
  change L.hom (_ - _) = L.hom z
  rw [map_sub, overlap_section g j _ hj b, overlap_section f i _ hi a,
    negative_overlap, positive_overlap]
  exact he

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
