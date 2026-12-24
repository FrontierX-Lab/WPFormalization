import Papers.WP.Proof.AlgebraicGeometry.ActualClosedImmersionRestrictionBySectionTests
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Equality of original morphisms detected by tests on the source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

universe u v

/-- Joint detection of sections detects equality of actual morphisms to a separated target. -/
theorem actualSeparatedMorphism_eq_of_sectionTests {S X Y : Scheme.{u}}
    (q : Y ⟶ S) [IsSeparated q] {ι : Type v} {Z : ι → Scheme.{u}}
    (p : ∀ j, Z j ⟶ X) (hp : ActualSchemeSectionTests p) {f g : X ⟶ Y}
    (h : f ≫ q = g ≫ q) (he : ∀ j, p j ≫ f = p j ≫ g) : f = g := by
  let w := pullback.lift f g h
  have hw (j : ι) : (p j ≫ f) ≫ pullback.diagonal q = p j ≫ w := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, w, pullback.lift_fst]
    · simpa only [Category.assoc, pullback.diagonal_snd, Category.comp_id, w, pullback.lift_snd]
        using he j
  let k := actualClosedImmersion_liftOfSectionTests p hp (pullback.diagonal q) w
    (fun j => p j ≫ f) hw
  have hk : k ≫ pullback.diagonal q = w :=
    actualClosedImmersion_liftOfSectionTests_fac p hp (pullback.diagonal q) w _ hw
  have h₁ := congrArg (fun a : X ⟶ pullback q q => a ≫ pullback.fst q q) hk
  have h₂ := congrArg (fun a : X ⟶ pullback q q => a ≫ pullback.snd q q) hk
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
    w, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
  exact h₁.symm.trans h₂

end WP.AlgebraicGeometry.MarkedCurves
