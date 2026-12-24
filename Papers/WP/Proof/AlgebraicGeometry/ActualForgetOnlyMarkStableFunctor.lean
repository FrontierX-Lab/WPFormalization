import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalUnmarkedStable
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkContractedFunctor

/-! The forgetful functor at a fixed locally Noetherian complex scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (h : 2 < 2 * g)

private abbrev U (F : StableMarkedCurveFamily S g 1) :=
  actualForgetOnlyMarkCanonical_unmarkedStable s F h
private abbrev D := actualForgetOnlyMarkContractedFunctor s h

private def arrow {F G : StableMarkedCurveFamily S g 1} (a : F ⟶ G) :
    U s h F ⟶ U s h G where
  iso := asIso ((D s h).map a)
  hom_over := actualForgetOnlyMarkGluedArrow_over s h a
  marks i := Fin.elim0 i

set_option maxRecDepth 3900 in
set_option maxHeartbeats 3200000 in
-- The projected families unfold to the same canonical images used for the arrow laws.
/-- Forget the sole mark and stabilize by the original canonical contraction.
This is a functor of groupoids for every fixed locally Noetherian complex base. -/
def actualForgetOnlyMarkStableFunctor :
    StableMarkedCurveFamily S g 1 ⥤ StableMarkedCurveFamily S g 0 where
  obj F := U s h F
  map a := arrow s h a
  map_id F := by
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    exact (D s h).map_id F
  map_comp {F G H} a b := by
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    exact (D s h).map_comp a b

/-- The universal section of the output family obtained by remembering
the image of the forgotten point. It may meet the singular locus. -/
def actualForgetOnlyMarkStablePoint (F : StableMarkedCurveFamily S g 1) :
    S ⟶ ((actualForgetOnlyMarkStableFunctor s h).obj F).prestable.curve :=
  actualForgetOnlyMarkContractedSection s F h

theorem actualForgetOnlyMarkStablePoint_section (F : StableMarkedCurveFamily S g 1) :
    actualForgetOnlyMarkStablePoint s h F ≫
      ((actualForgetOnlyMarkStableFunctor s h).obj F).prestable.projection = 𝟙 S :=
  actualForgetOnlyMarkContractedSection_over s F h

theorem actualForgetOnlyMarkStablePoint_closed (F : StableMarkedCurveFamily S g 1) :
    IsClosedImmersion (actualForgetOnlyMarkStablePoint s h F) :=
  actualForgetOnlyMarkContractedSection_closed s F h

theorem actualForgetOnlyMarkStablePoint_natural {F G : StableMarkedCurveFamily S g 1}
    (a : F ⟶ G) :
    actualForgetOnlyMarkStablePoint s h F ≫
        ((actualForgetOnlyMarkStableFunctor s h).map a).iso.hom =
      actualForgetOnlyMarkStablePoint s h G :=
  actualForgetOnlyMarkGluedArrow_point s h a

end WP.AlgebraicGeometry.MarkedCurves
