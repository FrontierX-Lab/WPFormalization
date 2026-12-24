import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageDisjointSections
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-! Actual marked comparisons are preserved by scalar refinements, on
both the structural projection and each ordered section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {T S B X Y : Scheme.{0}} {J : Type}

/-- A marked scalar comparison identifies each original section with the
unique lift determined by the two Cartesian projections. -/
theorem actualMarkedComparison_eq_scalarSection (s : T ⟶ S) (p : Y ⟶ S) (g : X ⟶ T)
    (E : X ≅ pullback s p) (hE : E.hom ≫ pullback.fst s p = g)
    (a : T ⟶ X) (ha : a ≫ g = 𝟙 T) (b : S ⟶ Y) (hb : b ≫ p = 𝟙 S)
    (hRead : a ≫ E.hom ≫ pullback.snd s p = s ≫ b) :
    a ≫ E.hom = actualScalarSection s p b hb := by
  apply pullback.hom_ext
  · rw [Category.assoc, hE, ha, actualScalarSection_fst]
  · rw [Category.assoc, hRead, actualScalarSection_snd]

/-- Refining the actual scalar extension preserves each ordered marked
readout and the comparison over the original base. -/
theorem exists_actualMarkedModel_scalarRefinement (u : T ⟶ S) (v : S ⟶ B) (q : T ⟶ B)
    (hq : u ≫ v = q) (p : Y ⟶ B) (g : X ⟶ T)
    (E : X ≅ pullback q p) (hE : E.hom ≫ pullback.fst q p = g)
    (a : J → (T ⟶ X)) (ha : ∀ j, a j ≫ g = 𝟙 T)
    (b : J → (B ⟶ Y)) (hb : ∀ j, b j ≫ p = 𝟙 B)
    (hRead : ∀ j, a j ≫ E.hom ≫ pullback.snd q p = q ≫ b j) :
    ∃ E' : X ≅ pullback u (pullback.fst v p),
      E'.hom ≫ pullback.fst _ _ = g ∧
      ∀ j, a j ≫ E'.hom ≫ pullback.snd _ _ = u ≫ actualScalarSection v p (b j) (hb j) := by
  subst q
  let A := pullbackRightPullbackFstIso v p u
  let E' := E ≪≫ A.symm
  refine ⟨E', ?_, fun j ↦ ?_⟩
  · change (E.hom ≫ A.inv) ≫ pullback.fst _ _ = g
    rw [Category.assoc, pullbackRightPullbackFstIso_inv_fst, hE]
  · apply pullback.hom_ext
    · change (a j ≫ (E.hom ≫ A.inv) ≫ pullback.snd _ _) ≫ pullback.fst v p =
        (u ≫ actualScalarSection v p (b j) (hb j)) ≫ pullback.fst v p
      simp only [Category.assoc, A, pullbackRightPullbackFstIso_inv_snd_fst,
        actualScalarSection_fst, Category.comp_id]
      rw [reassoc_of% hE, reassoc_of% (ha j)]
    · change (a j ≫ (E.hom ≫ A.inv) ≫ pullback.snd _ _) ≫ pullback.snd v p =
        (u ≫ actualScalarSection v p (b j) (hb j)) ≫ pullback.snd v p
      simp only [Category.assoc, A, pullbackRightPullbackFstIso_inv_snd_snd,
        actualScalarSection_snd, hRead]

end WP.AlgebraicGeometry.MarkedCurves
