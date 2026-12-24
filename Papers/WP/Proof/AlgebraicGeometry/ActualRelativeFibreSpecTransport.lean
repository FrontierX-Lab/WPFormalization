import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreRestrictIso
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineResidueOpenIso
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! Exact affine coordinates for the arbitrary-base pullback of the original comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

/-- The canonical comparison in a base change is natural in isomorphisms of its
source schemes and the scheme mapping to the base. -/
def actualBaseChangedRelativeMap_arrowIso
    {X Y S T X' Y' T' : Scheme.{0}} (f : X ⟶ Y) (q : Y ⟶ S) (u : T ⟶ S)
    (f' : X' ⟶ Y') (q' : Y' ⟶ S) (u' : T' ⟶ S)
    (eX : X ≅ X') (eY : Y ≅ Y') (eT : T ≅ T')
    (ef : eX.hom ≫ f' = f ≫ eY.hom)
    (eq : eY.hom ≫ q' = q) (eu : eT.hom ≫ u' = u) :
    Arrow.mk (actualBaseChangedRelativeMap f q u) ≅
      Arrow.mk (actualBaseChangedRelativeMap f' q' u') := by
  have ex : eX.hom ≫ (f' ≫ q') = f ≫ q := by
    rw [← Category.assoc, ef, Category.assoc, eq]
  let eL := asIso (pullback.map (f ≫ q) u (f' ≫ q') u' eX.hom eT.hom (𝟙 _)
    (by simpa only [Category.comp_id] using ex.symm)
    (by simpa only [Category.comp_id] using eu.symm))
  let eR := asIso (pullback.map q u q' u' eY.hom eT.hom (𝟙 _)
    (by simpa only [Category.comp_id] using eq.symm)
    (by simpa only [Category.comp_id] using eu.symm))
  refine Arrow.isoMk eL eR ?_
  apply pullback.hom_ext
  · simp [eL, eR, pullback.map]
    simpa only [Category.assoc] using congrArg
      (fun w : X ⟶ Y' => pullback.fst (f ≫ q) u ≫ w) ef
  · simp [eL, eR, pullback.map]

end WP.AlgebraicGeometry
