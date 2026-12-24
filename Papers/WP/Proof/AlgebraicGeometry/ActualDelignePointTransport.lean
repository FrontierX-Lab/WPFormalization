import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphScalar

/-! Arbitrary smooth sections and their canonical adjunction commute with both changes
of affine base and isomorphisms of marked families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction

open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
open WP.Geometry.SectionConormal.Comparison Sections

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "P" => Scheme.Modules.pullback
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase
local notation "omegaBase" => actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase

variable {g n : ℕ} {R S : Type} [CommRing R] [CommRing S]
    (C : StableMarkedCurveFamily (pt R) g n) [Smooth C.prestable.projection]
    (s : pt R ⟶ C.prestable.curve) (hs : s ≫ C.prestable.projection = 𝟙 _)

theorem point_base (t : pt S ⟶ pt R)
    [Smooth (cartesianStableFamily C t).prestable.projection]
    (v : pt S ⟶ (cartesianStableFamily C t).prestable.curve)
    (hv : v ≫ (cartesianStableFamily C t).prestable.projection = 𝟙 _)
    (e : v ≫ pullback.fst C.prestable.projection t = t ≫ s) :
    conormalMap s v _ t e ≫ (pointAdjunction _ v hv).hom =
      (P t).map (pointAdjunction C s hs).hom ≫ induced s v _ t e (omegaBase C t).hom := by
  let _ := separated C
  let _ := separated (cartesianStableFamily C t)
  let r := pullback.fst C.prestable.projection t
  let _ : IsAffineHom r := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom t)
  exact natural (atlas C) (atlas (cartesianStableFamily C t)) s v r t e
    (omegaBase C t).hom (Graph.base_preserves C t) _ (point_along C s hs) _
    (point_along _ v hv)

variable {C}

set_option maxHeartbeats 1300000 in
-- The two canonical atlases depend on the chosen family presentations.
theorem point_family {D : StableMarkedCurveFamily (pt R) g n} [Smooth D.prestable.projection]
    (a : D ⟶ C) (v : pt R ⟶ D.prestable.curve) (hv : v ≫ D.prestable.projection = 𝟙 _)
    (e : v ≫ a.iso.hom = 𝟙 _ ≫ s) :
    conormalMap s v a.iso.hom (𝟙 _) e ≫ (pointAdjunction D v hv).hom =
      (P (𝟙 _)).map (pointAdjunction C s hs).hom ≫ induced s v a.iso.hom (𝟙 _) e
        (actualStableCanonicalModuleLine_familyIso_arbitraryBase (F := C) (H := D) a).hom := by
  let _ := separated C
  let _ := separated D
  let b := actualCanonicalModuleAtlasLine_familyIso a.iso a.hom_over (atlas C) (atlas D)
  have hb : Preserves (atlas C) (atlas D) a.iso.hom b.hom := by
    intro y U V hU hp hV j l k x
    exact actualValuationAtlasDerivative_familyIso (atlas C) a.iso a.hom_over (atlas D)
      hU hp hV j l k x
  exact natural (atlas C) (atlas D) s v a.iso.hom (𝟙 _) e b.hom hb _
    (point_along C s hs) _ (point_along D v hv)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction
