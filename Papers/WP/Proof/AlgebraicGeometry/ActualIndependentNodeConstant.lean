import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSelectedPair

/-! The constant deformation away from the selected node preserves every rational point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice.Independent


local notation "k" => Spec (CommRingCat.of ℂ)

theorem constant {X R T : Scheme.{0}} [IsAffine X] [IsAffine T]
    (u : k ≅ R) (j : R ⟶ T) (σ : T ⟶ k) (hj : j ≫ σ = u.inv)
    (q : X ⟶ R) [LocallyOfFiniteType q] [Flat q] :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ T) (b : X ⟶ Y), IsAffine Y ∧ Flat p ∧
      LocallyOfFiniteType p ∧ IsPullback b q p j ∧
      ∀ r : k ⟶ X, r ≫ q = u.hom → ∃ t, (u.hom ≫ j) ≫ t = r ≫ b ∧ t ≫ p = 𝟙 _ := by
  let a := q ≫ u.inv
  let p := pullback.snd a σ
  have h₀ : (𝟙 X) ≫ a = (q ≫ j) ≫ σ := by rw [Category.id_comp,Category.assoc,hj]
  let b := pullback.lift _ _ h₀
  have hb : b ≫ pullback.fst a σ = 𝟙 _ := pullback.lift_fst _ _ _
  have he : b ≫ p = q ≫ j := pullback.lift_snd _ _ _
  let _ : IsAffineHom a := isAffineHom_of_isAffine _
  refine ⟨_,p,b,inferInstance,inferInstance,inferInstance,?_,?_⟩
  · refine IsPullback.of_right ?_ he (.of_hasPullback a σ)
    rw [hb,hj]
    exact IsPullback.of_horiz_isIso ⟨Category.id_comp _⟩
  intro r hr
  have h : (σ ≫ r) ≫ a = 𝟙 _ ≫ σ := by
    unfold a
    rw [Category.id_comp,Category.assoc,← Category.assoc r,hr,Iso.hom_inv_id,Category.comp_id]
  refine ⟨pullback.lift _ _ h,?_,pullback.lift_snd _ _ _⟩
  apply pullback.hom_ext
  · rw [Category.assoc,pullback.lift_fst,Category.assoc r,hb,Category.comp_id,Category.assoc,
      ← Category.assoc j,hj, Iso.hom_inv_id_assoc]
  rw [Category.assoc,Category.assoc r]
  change _ ≫ _ ≫ p = _ ≫ _ ≫ p
  rw [show pullback.lift _ _ h ≫ p = _ from pullback.lift_snd _ _ _,he,
    Category.comp_id,← Category.assoc,hr]

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice.Independent
