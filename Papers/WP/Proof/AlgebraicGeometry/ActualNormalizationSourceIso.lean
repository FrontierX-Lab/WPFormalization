import Mathlib.AlgebraicGeometry.Normalization

/-! Relative normalization keeps the same original target when the given
actual source is replaced through its supplied isomorphism over it. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {D E X : Scheme.{0}} (f : D ⟶ X) [QuasiCompact f] [QuasiSeparated f]
  (g : E ⟶ X) [QuasiCompact g] [QuasiSeparated g] (e : D ≅ E) (he : e.hom ≫ g = f)

private abbrev comparison :
    f.normalization ⟶ g.normalization :=
  f.normalizationDesc (e.hom ≫ g.toNormalization) g.fromNormalization
    (by rw [Category.assoc, g.toNormalization_fromNormalization, he])

omit [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g] in
include he in
private theorem inverse_over : e.inv ≫ f = g := by
  rw [← he, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 850000 in
-- The original normalization universal property identifies both composites with identities.
/-- An actual isomorphism of sources over the same scheme induces the
identical relative normalization over that original scheme. -/
def actualRelativeNormalizationIso_of_sourceIso : f.normalization ≅ g.normalization where
  hom := comparison f g e he
  inv := comparison g f e.symm (inverse_over f g e he)
  hom_inv_id := by
    let u := comparison f g e he
    let v := comparison g f e.symm (inverse_over f g e he)
    apply Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization
    · change f.toNormalization ≫ u ≫ v = f.toNormalization ≫ 𝟙 _
      rw [← Category.assoc]
      simp [u, v]
    · change (u ≫ v) ≫ f.fromNormalization = _
      simp [u, v]
    · exact Category.id_comp _
  inv_hom_id := by
    let u := comparison f g e he
    let v := comparison g f e.symm (inverse_over f g e he)
    apply Scheme.Hom.normalization.hom_ext g _ _ g.fromNormalization
    · change g.toNormalization ≫ v ≫ u = g.toNormalization ≫ 𝟙 _
      rw [← Category.assoc]
      simp [u, v]
    · change (v ≫ u) ≫ g.fromNormalization = _
      simp [u, v]
    · exact Category.id_comp _

/-- The normalization change-of-source isomorphism respects the actual
projection to the original shared target. -/
theorem actualRelativeNormalizationIso_of_sourceIso_over :
    (actualRelativeNormalizationIso_of_sourceIso f g e he).hom ≫ g.fromNormalization =
      f.fromNormalization :=
  f.normalizationDesc_comp (e.hom ≫ g.toNormalization) g.fromNormalization
    (by rw [Category.assoc, g.toNormalization_fromNormalization, he])

end WP.AlgebraicGeometry.MarkedCurves
