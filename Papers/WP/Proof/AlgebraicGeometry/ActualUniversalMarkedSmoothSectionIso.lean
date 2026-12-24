import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalCotangentSmoothLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalMarkedSectionPullback

/-! The actual universal chosen section agrees as a stable family with the original smooth-point construction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (F : StableMarkedCurveFamily S g 0)

private abbrev p := F.prestable.projection
private abbrev q := pullback.snd (p F) (p F)
private abbrev q' := stableUnpointedUniversalDiagonalProj_toNewPoint F
private abbrev v := (stableUnpointedSmoothOpen F).ι
private abbrev pV := stableUnpointedSmoothProjection F
private abbrev j := actualUniversalProduct_smoothPointOpen F
private abbrev c := stableUnpointedUniversalDiagonalProj_toProduct F

omit [IsLocallyNoetherian S] [S.IsSeparated] in
private theorem iteratedSmoothProduct_open :
    (iteratedPullbackIso (p F) (p F) (v F)).hom ≫ j F = pullback.fst (q F) (v F) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, actualUniversalProduct_smoothPointOpen, pullback.lift_fst,
      Category.comp_id]
    exact iteratedPullbackIso_fst (p F) (p F) (v F)
  · simp only [Category.assoc, actualUniversalProduct_smoothPointOpen, pullback.lift_snd,
      pullback.condition]
    exact iteratedPullbackIso_snd_assoc (p F) (p F) (v F) (v F)

/-- The precise arbitrary-section contraction is an isomorphism after
specializing its actual section to the smooth-point open. -/
theorem actualUniversalSectionContraction_smoothOpen_isIso :
    IsIso (actualUniversalSectionContraction F (v F)) := by
  let e := iteratedPullbackIso (p F) (p F) (v F)
  have H := actualPullbackUniversalSectionContraction_isPullback F (v F)
  have H' : IsPullback (pullback.fst (q' F) (v F)) (actualUniversalSectionContraction F (v F)) (c F) (j F) :=
    H.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      (by simp) (by simp [actualUniversalSectionContraction, e])
      (by simp) (by simpa only [Iso.refl_hom, Category.comp_id, e] using (iteratedSmoothProduct_open F).symm)
  have h := actualUniversalContraction_smoothPoint_isIso F
  have hComp : IsIso (H'.isoPullback.hom ≫ pullback.snd (c F) (j F)) := inferInstance
  rw [H'.isoPullback_hom_snd] at hComp
  exact hComp

/-- The actual whole canonical family pulled back to smooth choices is
isomorphic to the unchanged original family with its tautological marked point. -/
def actualUniversalMarkedSmoothFamilyIso :
    actualMarkedFamilyOfUniversalSection F (v F) ≅ stableUnpointedUniversalSmoothMarkedFamily F := by
  let e := actualUniversalSectionContraction F (v F)
  have he : IsIso e := actualUniversalSectionContraction_smoothOpen_isIso F
  let E : actualMarkedFamilyOfUniversalSection F (v F) ⟶ stableUnpointedUniversalSmoothMarkedFamily F := {
    iso := asIso e
    hom_over := by
      change actualUniversalSectionContraction F (v F) ≫ pullback.snd (p F) (v F ≫ p F) = _
      rw [actualUniversalSectionContraction, Category.assoc, iteratedPullbackIso_snd,
        actualPullbackUniversalSectionContraction_snd]
    marks := by
      intro k
      have hk : k = 0 := Subsingleton.elim _ _
      subst k
      exact actualUniversalSectionContraction_mark F (v F) }
  exact asIso E

end WP.AlgebraicGeometry.MarkedCurves
