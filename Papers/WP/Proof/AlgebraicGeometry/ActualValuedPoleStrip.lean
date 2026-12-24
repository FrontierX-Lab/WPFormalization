import Papers.WP.Proof.AlgebraicGeometry.ActualValuedCurveGlue

/-! Separating marked sections over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.AffineH1 WP.Geometry.RelativeP1 ConicContraction
open Opposite

local notation "J" => Spec (CommRingCat.of (LaurentPolynomial R))

theorem injective_overlap : Function.Injective (overlapMorphism R false).appTop := by
  let L := Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial R))
  let E := Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))
  have he : (overlapMorphism R false).appTop ≫ L.hom =
      E.hom ≫ CommRingCat.ofHom (overlapRingMap R false) := Scheme.ΓSpecIso_naturality _
  intro a b hab
  apply (ConcreteCategory.bijective_of_isIso E.hom).injective
  have h : Function.Injective (overlapRingMap R false) := by
    rw [negative_overlap, positive_overlap]
    exact LaurentPolynomial.invert.injective.comp Polynomial.toLaurent_injective
  apply h
  change (E.hom ≫ CommRingCat.ofHom (overlapRingMap R false)) a =
    (E.hom ≫ CommRingCat.ofHom (overlapRingMap R false)) b
  rw [← he]
  exact congrArg L.hom hab

set_option maxHeartbeats 950000 in
-- Use the Laurent decomposition to extend each function after subtracting a polynomial.
/-- The complement of the unchanged pole has precisely polynomial sections
if the full proper curve has only constants. -/
theorem pole_strip {q : S ⟶ Spec (CommRingCat.of R)}
    {i : T ⟶ S} {j : Spec (CommRingCat.of (Polynomial R)) ⟶ S}
    [IsOpenImmersion i] [IsOpenImmersion j]
    {f : Spec (CommRingCat.of (LaurentPolynomial R)) ⟶ T}
    (H : IsPullback f (overlapMorphism R true) i j)
    (hc : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j)
    (h : Function.Surjective (GroundSections.constants q))
    (p : T ⟶ A) (hp : i ≫ q = p ≫ axis R)
    (hf : f ≫ p = overlapMorphism R false) : IsIso p.appTop := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b hab
    apply injective_overlap
    rw [← hf, Scheme.Hom.comp_appTop]
    exact congrArg f.appTop hab
  intro a
  have hd := laurent_difference (f ≫ p) (overlapMorphism R true) (𝟙 A) (𝟙 A)
    (by rw [Category.comp_id, hf]) (Category.comp_id _)
  obtain ⟨z,b,hb⟩ := hd (f.appTop a)
  have ha : f.appTop (a + p.appTop z) = (overlapMorphism R true).appTop b := by
    rw [map_add, ← hb, Scheme.Hom.comp_appTop]
    exact sub_add_cancel _ _
  obtain ⟨s,hs⟩ := glue q i j H hc _ _ ha
  obtain ⟨r,rfl⟩ := h s
  have hr : p.appTop (GroundSections.constants (axis R) r) = a + p.appTop z := by
    rw [← hs]
    have e : GroundSections.constants (axis R) ≫ p.appTop =
        GroundSections.constants q ≫ i.appTop := by
      rw [GroundSections.constants_naturality, GroundSections.constants_naturality, hp]
    exact ConcreteCategory.congr_hom e r
  refine ⟨GroundSections.constants (axis R) r - z, ?_⟩
  change p.appTop (_ - z) = a
  rw [map_sub, hr, add_sub_cancel_right]

end WP.AlgebraicGeometry.MarkedCurves.SepTree
