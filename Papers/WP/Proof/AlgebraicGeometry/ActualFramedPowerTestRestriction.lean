import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingGroundPullback
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedPseudofunctorDescentProjections

/-! Zero coefficients and direct versus iterated scalar tests for a prescribed power. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y Z S W : Scheme.{0}} {R T : Type} [CommRing R] [CommRing T]

/-- The first projection of a repeated pullback factors through the corresponding
arrow on the direct test, with the actual commuting triangle on the ground schemes. -/
theorem actualFramedPowerTest_iterated (p : X ⟶ S) (t : Y ⟶ S)
    (b : Z ⟶ Y) (l : Z ⟶ S) (h : b ≫ t = l) (f g : pullback p t ⟶ W)
    (e : markedCartesianRestriction p t b l h ≫ f = markedCartesianRestriction p t b l h ≫ g) :
    pullback.fst (pullback.snd p t) b ≫ f = pullback.fst (pullback.snd p t) b ≫ g := by
  let i := pullback.fst (pullback.snd p t) b
  let j := pullback.snd (pullback.snd p t) b
  have hj : i ≫ pullback.snd p t = j ≫ b := pullback.condition
  let a := pullback.lift (i ≫ pullback.fst p t) j (show (i ≫ pullback.fst p t) ≫ p = j ≫ l by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hj, Category.assoc, h])
  have ha : a ≫ markedCartesianRestriction p t b l h = i := by
    apply pullback.hom_ext
    · rw [Category.assoc, markedCartesianRestriction_fst]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, markedCartesianRestriction, pullback.lift_snd, ← Category.assoc, hj]
      exact congrArg (fun k => k ≫ b) (pullback.lift_snd _ _ _)
  change i ≫ f = i ≫ g
  rw [← ha, Category.assoc, Category.assoc, e]

section Frames

variable {ι κ : Type} {M : X.Modules} {N : Y.Modules}
    (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (P : κ → Y.Opens)
    (G : ∀ i, N.over (P i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (P i)))
    (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of T))
    (f : Y ⟶ X) (e : (Scheme.Modules.pullback f).obj M ≅ N)
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j

/-- Zero pullback of each original coefficient kills the same homogeneous section
after passing to the chosen target frames. -/
theorem actualFramedPowerTest_ground_zero (d : ℕ)
    (s : actualZariskiLinePowerSections O (u O F) d)
    (h : ∀ i, f.app ((⊤ : X.Opens) ⊓ O i) (s.val i) = 0) :
    actualRankOneSectionRing_groundPullbackToFrames O F P G q p f e hO hP
        (actualAffineSectionRing_gradeInclusion q O (u O F) d s) = 0 := by
  have hz : actualZariskiLinePowerSections_pullback O (u O F) f d s = 0 :=
    Subtype.ext (funext h)
  have hs : actualZariskiLineSectionRing_pullback O (u O F) f
      (DirectSum.of (actualZariskiLinePowerSections O (u O F)) d s) = 0 := by
    rw [actualZariskiLineSectionRing_pullback_of, hz, map_zero]
  let x := DirectSum.of (actualZariskiLinePowerSections O (u O F)) d s
  have h₁ := DFunLike.congr_fun
    (actualRankOneSectionRing_pullbackToFrames_eq_reframePullback O F f e hO P G hP) x
  refine h₁.trans ?_
  let j := (actualRankOneSectionRing_reframePullback O F P G f e hO hP).toRingHom
  change j (actualZariskiLineSectionRing_pullback O (u O F) f x) = 0
  exact (congrArg j hs).trans (map_zero _)

end Frames

end WP.AlgebraicGeometry.MarkedCurves
