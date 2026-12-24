import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkAffineArrow

/-! An actual arrow of the original marked families induces an arrow of their
glued canonical images. There is no assumption of existence of the descended map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (h : 2 < 2 * g)
    (F G : StableMarkedCurveFamily S g 1)
    (a : MarkedFamilyIso F.prestable.projection G.prestable.projection
      F.prestable.marks G.prestable.marks)

private abbrev D := actualForgetOnlyMarkCanonicalAffineDiagram s F h
private abbrev c := actualForgetOnlyMarkCanonicalAffineComparison s F h
private abbrev C := actualForgetOnlyMarkCanonicalAffineGluedComparison s F h
private abbrev Y := actualForgetOnlyMarkCanonicalAffineGlued s F h
private abbrev t := stableFamilyAffineOpenTotal F

set_option maxRecDepth 3600 in
set_option maxHeartbeats 4200000 in
-- The affine restriction on the source has to be compared with the inclusion in the colimit.
private theorem local_arrow (i : S.affineOpens) :
    ∃ b : (D s h F).obj i ⟶ Y s h G,
      c s h F i ≫ b = t F i ≫ a.iso.hom ≫ C s h G := by
  obtain ⟨u, hu, _⟩ := actualForgetOnlyMarkCanonicalAffine_uniqueArrow s h F G a i
  refine ⟨u ≫ colimit.ι (D s h G) i, ?_⟩
  let e := a.cartesian (stableAffineOpenBase i) F.prestable.section_eq G.prestable.section_eq
  have he : e.iso.hom ≫ t G i = t F i ≫ a.iso.hom :=
    MarkedFamilyIso.cartesian_hom_fst a _ _ _
  have hg : c s h G i ≫ colimit.ι (D s h G) i = t G i ≫ C s h G :=
    (actualForgetOnlyMarkCanonicalAffineGluedComparison_chart s G h i).symm
  rw [← Category.assoc, hu, Category.assoc, hg, ← Category.assoc, he, Category.assoc]

private abbrev b (i : S.affineOpens) := (local_arrow s h F G a i).choose

private theorem local_square (i : S.affineOpens) :
    c s h F i ≫ b s h F G a i = t F i ≫ a.iso.hom ≫ C s h G :=
  (local_arrow s h F G a i).choose_spec

set_option maxHeartbeats 2700000 in
-- The same epimorphism controls all chart choices and their restrictions.
private def arrowCone : Cocone (D s h F) where
  pt := Y s h G
  ι :=
    { app := b s h F G a
      naturality := by
        intro i j f
        change (D s h F).map f ≫ b s h F G a j = b s h F G a i ≫ 𝟙 _
        let _ : Epi (c s h F i) :=
          actualForgetOnlyMarkCanonicalAffineComparison_epi s F h i
        apply (cancel_epi (c s h F i)).mp
        rw [Category.comp_id, ← Category.assoc,
          actualForgetOnlyMarkCanonicalAffineDiagram_comparison, Category.assoc,
          local_square, local_square, ← Category.assoc, stableFamilyAffineOpenMap_total] }

/-- The induced map of the actual canonical images, obtained by gluing
the unique arrows on the original affine base opens. -/
def actualForgetOnlyMarkGluedArrow : Y s h F ⟶ Y s h G :=
  colimit.desc (D s h F) (arrowCone s h F G a)

set_option maxRecDepth 3400 in
set_option maxHeartbeats 4900000 in
-- Restrict the comparison to the directed cover on the original family.
/-- The induced arrow commutes with the contraction on the whole family. -/
theorem actualForgetOnlyMarkGluedArrow_square :
    C s h F ≫ actualForgetOnlyMarkGluedArrow s h F G a = a.iso.hom ≫ C s h G := by
  let U : F.prestable.curve.OpenCover := S.directedAffineCover.pullback₁ F.prestable.projection
  apply Scheme.Cover.hom_ext U
  intro i
  let l : U.X i ⟶ (stableFamilyAffineOpen F i).prestable.curve :=
    pullback.lift (pullback.fst F.prestable.projection i.val.ι)
      (pullback.snd F.prestable.projection i.val.ι ≫ i.property.isoSpec.hom)
      (by
        rw [Category.assoc, i.property.isoSpec_hom_fromSpec]
        exact pullback.condition)
  have hl : l ≫ t F i = U.f i := pullback.lift_fst _ _ _
  have hc : t F i ≫ C s h F = c s h F i ≫ colimit.ι (D s h F) i :=
    actualForgetOnlyMarkCanonicalAffineGluedComparison_chart s F h i
  have hb : colimit.ι (D s h F) i ≫ actualForgetOnlyMarkGluedArrow s h F G a =
      b s h F G a i := colimit.ι_desc (arrowCone s h F G a) i
  rw [← hl, Category.assoc, ← Category.assoc (t F i), hc, Category.assoc, hb, local_square,
    Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves
