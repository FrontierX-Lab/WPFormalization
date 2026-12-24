import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageDisjointSections
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedProjectiveBaseChange

/-! The actual short projective cubic and section on the base-first pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (A B : R)

private abbrev j := Spec.map (CommRingCat.ofHom (algebraMap R S))
private abbrev A' := algebraMap R S A
private abbrev B' := algebraMap R S B

/-- The actual base-changed short cubic identified with the base-first pullback. -/
def projectiveCurveBaseChangeBaseFirst :
    projectiveCurve S (A' R S A) (B' R S B) ≅ pullback (j R S) (toBase R A B) :=
  projectiveCurveBaseChange R S A B ≪≫ pullbackSymmetry (toBase R A B) (j R S)

@[reassoc]
theorem projectiveCurveBaseChangeBaseFirst_fst :
    (projectiveCurveBaseChangeBaseFirst R S A B).hom ≫ pullback.fst (j R S) (toBase R A B) =
      toBase S (A' R S A) (B' R S B) := by
  rw [projectiveCurveBaseChangeBaseFirst, Iso.trans_hom, Category.assoc,
    pullbackSymmetry_hom_comp_fst, projectiveCurveBaseChange_toBase]

theorem projectiveCurveBaseChangeBaseFirst_mark :
    mark S (A' R S A) (B' R S B) ≫ (projectiveCurveBaseChangeBaseFirst R S A B).hom =
      actualScalarSection (j R S) (toBase R A B) (mark R A B) (mark_section R A B) := by
  rw [projectiveCurveBaseChangeBaseFirst, Iso.trans_hom, ← Category.assoc,
    projectiveCurveBaseChange_mark]
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, actualScalarSection_fst]
    exact pullback.lift_snd _ _ _
  · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, actualScalarSection_snd]
    exact pullback.lift_fst _ _ _

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
