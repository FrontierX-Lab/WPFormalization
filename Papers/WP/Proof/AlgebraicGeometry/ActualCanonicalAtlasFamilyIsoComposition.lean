import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasSchemeIsoComposition

/-! The actual canonical line comparisons compose for independently
chosen atlases on all three original relative schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X Y Z : Scheme.{0}}
  [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of R)}
  {r : Z ⟶ Spec (CommRingCat.of R)}
  (e : Y ≅ X) (he : e.hom ≫ p = q) (d : Z ≅ Y) (hd : d.hom ≫ q = r)
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
  (G : ∀ y : Y, ActualRelativeCanonicalModuleFrame q y)
  (H : ∀ z : Z, ActualRelativeCanonicalModuleFrame r z)

/-- The actual relative family isomorphisms compose even when the
intermediate canonical frames are chosen independently. -/
theorem actualCanonicalModuleAtlasLine_familyIso_comp_anyChoice :
    (Scheme.Modules.pullback d.hom).mapIso (actualCanonicalModuleAtlasLine_familyIso e he F G) ≪≫
        actualCanonicalModuleAtlasLine_familyIso d hd G H =
      (Scheme.Modules.pullbackComp d.hom e.hom).app (actualCanonicalModuleAtlasLine F) ≪≫
        actualCanonicalModuleAtlasLine_familyIso (d ≪≫ e)
          (by rw [Iso.trans_hom, Category.assoc, he, hd]) F H := by
  let A := actualCanonicalModuleAtlas_transportIsoFrames e he F
  rw [← actualCanonicalModuleAtlasLine_familyIso_targetChoice e he F A G, Functor.mapIso_trans,
    Iso.trans_assoc, actualCanonicalModuleAtlasLine_familyIso_sourceChoice d hd A G H]
  exact actualCanonicalModuleAtlasLine_familyIso_comp e he F d hd H

end WP.AlgebraicGeometry.MarkedCurves
