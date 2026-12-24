import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceSmoothAffine

/-! Smoothness from existence on the one-dimensional socle extensions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

variable {X Y Z : Scheme.{0}} (p : X ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of ℂ))

theorem baseChange (h : Condition p q) (g : Z ⟶ Y) :
    Condition (pullback.snd p g) (g ≫ q) := by
  intro A _ _ _ σ ρ he x hx hxm hk s hs z hz
  obtain ⟨t, ht, ht'⟩ := h σ ρ he x hx hxm hk (s ≫ g)
    ((Category.assoc _ _ _).trans hs) (z ≫ pullback.fst p g)
    (by rw [Category.assoc, pullback.condition, ← Category.assoc, hz, Category.assoc])
  refine ⟨pullback.lift t s ht, pullback.lift_snd _ _ _, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ht']
  rw [Category.assoc, pullback.lift_snd, hz]

private theorem over_affine {B : CommRingCat.{0}}
    (p : X ⟶ Spec B) (q : Spec B ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType q] [LocallyOfFiniteType p] (h : Condition p q) : Smooth p := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) X.affineCover).mpr
  intro i
  exact smooth_affine (X.affineCover.f i ≫ p) q (h.source _)

/-- For locally finite type complex schemes, existence of lifts along the one-dimensional
small extensions of local Artin complex algebras with residue ℂ suffices for smoothness. -/
theorem smooth [LocallyOfFiniteType q] [LocallyOfFiniteType p] (h : Condition p q) :
    Smooth p := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @Smooth) Y.affineCover).mpr
  intro i
  exact over_affine (pullback.snd p (Y.affineCover.f i)) (Y.affineCover.f i ≫ q)
    (baseChange p q h _)


end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
