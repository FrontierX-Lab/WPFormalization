import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! Normalizing the genuine point of an original closed subscheme is
compatible with its original closed immersion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {D A X : Scheme.{0}} (f : D ⟶ A) [QuasiCompact f] [QuasiSeparated f]
  (i : A ⟶ X) [IsClosedImmersion i]

private abbrev normalizedToClosed : (f ≫ i).normalization ⟶ A :=
  (f ≫ i).normalizationDesc f i rfl

private abbrev normalizationFromClosed : f.normalization ⟶ (f ≫ i).normalization :=
  f.normalizationDesc (f ≫ i).toNormalization (normalizedToClosed f i) (by simp)

private abbrev normalizationToClosed : (f ≫ i).normalization ⟶ f.normalization :=
  (f ≫ i).normalizationDesc f.toNormalization (f.fromNormalization ≫ i) (by simp)

private theorem normalizationFromClosed_over :
    normalizationFromClosed f i ≫ (f ≫ i).fromNormalization = f.fromNormalization ≫ i := by
  let a := normalizationFromClosed f i
  let s := normalizedToClosed f i
  calc
    _ = a ≫ (s ≫ i) :=
      congrArg (a ≫ ·) ((f ≫ i).normalizationDesc_comp f i rfl).symm
    _ = _ := by
      rw [← Category.assoc]
      exact congrArg (· ≫ i) (f.normalizationDesc_comp _ _ _)

set_option maxHeartbeats 1000000 in
-- Compare each composite using the common original point and its original target.
/-- The normalization of the original diagram with the closed target
agrees with normalization over the original closed immersion. -/
def actualNormalizationClosedTargetIso :
    f.normalization ≅ (f ≫ i).normalization where
  hom := normalizationFromClosed f i
  inv := normalizationToClosed f i
  hom_inv_id := by
    let s := normalizedToClosed f i
    let a := normalizationFromClosed f i
    let b := normalizationToClosed f i
    have hb : b ≫ f.fromNormalization = s := by
      apply (cancel_mono i).mp
      simp [b, s]
    apply Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization
    · change f.toNormalization ≫ a ≫ b = f.toNormalization ≫ 𝟙 _
      rw [← Category.assoc]
      simp [a, b]
    · change (a ≫ b) ≫ f.fromNormalization = _
      rw [Category.assoc, hb]
      exact f.normalizationDesc_comp _ _ _
    · exact Category.id_comp _
  inv_hom_id := by
    let a := normalizationFromClosed f i
    let b := normalizationToClosed f i
    have ha : a ≫ (f ≫ i).fromNormalization = f.fromNormalization ≫ i :=
      normalizationFromClosed_over f i
    apply Scheme.Hom.normalization.hom_ext (f ≫ i) _ _ (f ≫ i).fromNormalization
    · change (f ≫ i).toNormalization ≫ b ≫ a = (f ≫ i).toNormalization ≫ 𝟙 _
      rw [← Category.assoc]
      simp [a, b]
    · change (b ≫ a) ≫ (f ≫ i).fromNormalization = _
      rw [Category.assoc, ha]
      exact (f ≫ i).normalizationDesc_comp _ _ _
    · exact Category.id_comp _

/-- The closed-target normalization comparison preserves its genuine
morphism to the original target scheme. -/
theorem actualNormalizationClosedTargetIso_over :
    (actualNormalizationClosedTargetIso f i).hom ≫ (f ≫ i).fromNormalization =
      f.fromNormalization ≫ i :=
  normalizationFromClosed_over f i

end WP.AlgebraicGeometry.MarkedCurves
