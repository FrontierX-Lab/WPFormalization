import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGluedArrow

/-! Functorial contraction of one-marked families with their distinguished image point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (h : 2 < 2 * g)

private abbrev C (F : StableMarkedCurveFamily S g 1) :=
  actualForgetOnlyMarkCanonicalAffineGluedComparison s F h
private abbrev Q (F : StableMarkedCurveFamily S g 1) :=
  actualForgetOnlyMarkCanonicalAffineGluedProjection s F h
private abbrev A {F G : StableMarkedCurveFamily S g 1} (a : F ⟶ G) :=
  actualForgetOnlyMarkGluedArrow s h F G a

variable {F G : StableMarkedCurveFamily S g 1}

@[reassoc]
private theorem square (a : F ⟶ G) :
    C s h F ≫ A s h a = a.iso.hom ≫ C s h G :=
  actualForgetOnlyMarkGluedArrow_square s h F G a

theorem actualForgetOnlyMarkGluedArrow_over (a : F ⟶ G) :
    A s h a ≫ Q s h G = Q s h F := by
  let _ : Epi (C s h F) := actualForgetOnlyMarkCanonicalAffineGluedComparison_epi s F h
  apply (cancel_epi (C s h F)).mp
  have hq (B : StableMarkedCurveFamily S g 1) :
      C s h B ≫ Q s h B = B.prestable.projection :=
    actualForgetOnlyMarkCanonicalAffineGluedComparison_over s B h
  rw [← Category.assoc, square, Category.assoc, hq, hq, a.hom_over]

/-- The image point is preserved even when it is the node formed by contraction. -/
theorem actualForgetOnlyMarkGluedArrow_point (a : F ⟶ G) :
    actualForgetOnlyMarkContractedSection s F h ≫ A s h a =
      actualForgetOnlyMarkContractedSection s G h := by
  change (F.prestable.marks 0 ≫ C s h F) ≫ A s h a = G.prestable.marks 0 ≫ C s h G
  rw [Category.assoc, square, ← Category.assoc, a.marks]

set_option maxHeartbeats 1800000 in
-- Cancel the actual epimorphism for both identity and composition laws.
/-- The glued canonical image is a functor on the groupoid of stable marked
families. Both the projection and the section below are on its actual objects. -/
def actualForgetOnlyMarkContractedFunctor : StableMarkedCurveFamily S g 1 ⥤ Scheme.{0} where
  obj F := actualForgetOnlyMarkCanonicalAffineGlued s F h
  map a := A s h a
  map_id F := by
    let _ : Epi (C s h F) := actualForgetOnlyMarkCanonicalAffineGluedComparison_epi s F h
    apply (cancel_epi (C s h F)).mp
    rw [square, Category.comp_id]
    exact Category.id_comp _
  map_comp {F G H} a b := by
    let _ : Epi (C s h F) := actualForgetOnlyMarkCanonicalAffineGluedComparison_epi s F h
    apply (cancel_epi (C s h F)).mp
    rw [← Category.assoc (C s h F) (A s h a), square, square, Category.assoc, square]
    exact Category.assoc _ _ _

/-- Projection of each contracted curve is natural for marked arrows. -/
def actualForgetOnlyMarkContractedProjection :
    actualForgetOnlyMarkContractedFunctor s h ⟶
      (Functor.const (StableMarkedCurveFamily S g 1)).obj S where
  app F := Q s h F
  naturality {F G} a := by
    change A s h a ≫ Q s h G = Q s h F ≫ 𝟙 _
    rw [Category.comp_id, actualForgetOnlyMarkGluedArrow_over]

/-- The closed section is natural on the whole groupoid, with no choice of a
lift along the contraction in the inverse direction. -/
def actualForgetOnlyMarkContractedPoint :
    (Functor.const (StableMarkedCurveFamily S g 1)).obj S ⟶
      actualForgetOnlyMarkContractedFunctor s h where
  app F := actualForgetOnlyMarkContractedSection s F h
  naturality {F G} a := by
    change 𝟙 S ≫ actualForgetOnlyMarkContractedSection s G h =
      actualForgetOnlyMarkContractedSection s F h ≫ A s h a
    rw [Category.id_comp, actualForgetOnlyMarkGluedArrow_point]

theorem actualForgetOnlyMarkContractedPoint_section :
    actualForgetOnlyMarkContractedPoint s h ≫ actualForgetOnlyMarkContractedProjection s h =
      𝟙 _ := by
  apply NatTrans.ext
  funext B
  exact actualForgetOnlyMarkContractedSection_over s B h

end WP.AlgebraicGeometry.MarkedCurves
