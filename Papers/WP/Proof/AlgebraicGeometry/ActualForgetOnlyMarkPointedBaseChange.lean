import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkContractedFunctor
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkUniversalEpimorphism

/-! The unique descent of an original family isomorphism after base change
preserves the contracted point, without smoothness of that point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (h : 2 < 2 * g)
    (y : T ⟶ S)

private abbrev q (F : StableMarkedCurveFamily S g 1) :=
  actualForgetOnlyMarkCanonicalAffineGluedProjection s F h
private abbrev m (F : StableMarkedCurveFamily S g 1) (_ : Fin 1) :=
  actualForgetOnlyMarkContractedSection s F h
private abbrev c (F : StableMarkedCurveFamily S g 1) :=
  actualForgetOnlyMarkCanonicalAffineGluedComparison s F h
private abbrev C (F : StableMarkedCurveFamily S g 1) :=
  actualForgetOnlyMarkPulledComparison s F h y
private theorem hm (F : StableMarkedCurveFamily S g 1) (i : Fin 1) :
    m s h F i ≫ q s h F = 𝟙 S := actualForgetOnlyMarkContractedSection_over s F h

variable {F G : StableMarkedCurveFamily S g 1} (a : F ⟶ G)

private abbrev A := a.cartesian y F.prestable.section_eq G.prestable.section_eq

private def pointArrow : MarkedFamilyIso (q s h F) (q s h G) (m s h F) (m s h G) where
  iso := asIso ((actualForgetOnlyMarkContractedFunctor s h).map a)
  hom_over := actualForgetOnlyMarkGluedArrow_over s h a
  marks _ := actualForgetOnlyMarkGluedArrow_point s h a

/-- A marked arrow on the original family yields a pointed isomorphism after
every base change, including base change to a nonreduced scheme. -/
def actualForgetOnlyMarkPointedBaseChange :
    MarkedFamilyIso (pullback.snd (q s h F) y) (pullback.snd (q s h G) y)
      (cartesianMarks (q s h F) y (m s h F) (hm s h F))
      (cartesianMarks (q s h G) y (m s h G) (hm s h G)) :=
  (pointArrow s h a).cartesian y (hm s h F) (hm s h G)

set_option maxHeartbeats 2100000 in
-- Compare the original marked isomorphism and its descent along two pullback projections.
theorem actualForgetOnlyMarkPointedBaseChange_square :
    C s h y F ≫ (actualForgetOnlyMarkPointedBaseChange s h y a).iso.hom =
      (A y a).iso.hom ≫ C s h y G := by
  have fst (B : StableMarkedCurveFamily S g 1) :
      C s h y B ≫ pullback.fst (q s h B) y =
        pullback.fst B.prestable.projection y ≫ c s h B := pullback.lift_fst _ _ _
  have snd (B : StableMarkedCurveFamily S g 1) :
      C s h y B ≫ pullback.snd (q s h B) y = pullback.snd B.prestable.projection y :=
    pullback.lift_snd _ _ _
  have sq : c s h F ≫ (pointArrow s h a).iso.hom = a.iso.hom ≫ c s h G :=
    actualForgetOnlyMarkGluedArrow_square s h F G a
  apply pullback.hom_ext
  · rw [Category.assoc, actualForgetOnlyMarkPointedBaseChange,
      MarkedFamilyIso.cartesian_hom_fst, ← Category.assoc, fst, Category.assoc, sq,
      Category.assoc (A y a).iso.hom, fst, ← Category.assoc (A y a).iso.hom,
      A, MarkedFamilyIso.cartesian_hom_fst, Category.assoc]
  · rw [Category.assoc, (actualForgetOnlyMarkPointedBaseChange s h y a).hom_over,
      snd, Category.assoc, snd, (A y a).hom_over]

/-- The lifted comparison alone determines the underlying morphism over
any locally Noetherian test. There is no further choice of an action at the node. -/
theorem actualForgetOnlyMarkPointedBaseChange_unique [IsLocallyNoetherian T]
    (b : pullback (q s h F) y ⟶ pullback (q s h G) y)
    (hb : C s h y F ≫ b = (A y a).iso.hom ≫ C s h y G) :
    b = (actualForgetOnlyMarkPointedBaseChange s h y a).iso.hom := by
  let _ : Epi (C s h y F) := actualForgetOnlyMarkPulledComparison_epi s h y F
  exact (cancel_epi (C s h y F)).mp
    (hb.trans (actualForgetOnlyMarkPointedBaseChange_square s h y a).symm)

end WP.AlgebraicGeometry.MarkedCurves
