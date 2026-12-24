import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGluedDescent

/-! Effectivity of the global contraction over all the original affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedComparison s F h
private abbrev X := F.prestable.curve

/-- Equal composites from the kernel pair suffice for descent on the original
scheme, even if its base is nonreduced. -/
theorem actualForgetOnlyMarkCanonicalGlued_desc_iff {Z : Scheme.{0}} (m : X F ⟶ Z) :
    (∃! u : actualForgetOnlyMarkCanonicalAffineGlued s F h ⟶ Z, q s F h ≫ u = m) ↔
      pullback.fst (q s F h) (q s F h) ≫ m = pullback.snd (q s F h) (q s F h) ≫ m := by
  constructor
  · rintro ⟨u, hu, _⟩
    rw [← hu, ← Category.assoc, pullback.condition, Category.assoc]
  · intro he
    refine actualForgetOnlyMarkCanonicalGlued_existsUnique_desc s F h m ?_
    intro x y hxy
    obtain ⟨z, hx, hy⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := q s F h) (g := q s F h) x y hxy
    simpa only [Scheme.Hom.comp_apply, hx, hy] using
      congrArg (fun k : pullback (q s F h) (q s F h) ⟶ Z => k z) he

/-- The canonical image is the effective quotient by the global kernel pair. -/
theorem actualForgetOnlyMarkCanonicalGlued_effectiveEpi : EffectiveEpi (q s F h) := by
  have desc {Z : Scheme.{0}} (m : X F ⟶ Z)
      (hm : ∀ {W : Scheme.{0}} (a b : W ⟶ X F), a ≫ q s F h = b ≫ q s F h → a ≫ m = b ≫ m) :
      ∃! u : actualForgetOnlyMarkCanonicalAffineGlued s F h ⟶ Z, q s F h ≫ u = m :=
    (actualForgetOnlyMarkCanonicalGlued_desc_iff s F h m).mpr (hm _ _ pullback.condition)
  exact ⟨⟨{
    desc := fun {_} m hm => (desc m hm).choose
    fac := fun {_} m hm => (desc m hm).choose_spec.1
    uniq := fun {_} m hm v hv => (desc m hm).choose_spec.2 v hv
  }⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
