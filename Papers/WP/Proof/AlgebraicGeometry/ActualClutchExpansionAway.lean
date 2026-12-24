import Papers.WP.Proof.AlgebraicGeometry.ActualClutchAwayFromImage

/-! The expansion is unchanged off the image of the supplied section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable StableMarkedFamilyOver

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {S T X Y U V : Scheme.{0}} {g n : ℕ}

theorem expansion_away [IsLocallyNoetherian S] [S.IsSeparated]
    (F : StableMarkedCurveFamily S g 0) (s : S ⟶ F.prestable.curve)
    (hs : s ≫ F.prestable.projection = 𝟙 S) :
    Away (actualUniversalExpansionToOriginal F s) s := by
  let p := F.prestable.projection
  let q := pullback.snd p p
  let a := actualPullbackUniversalSectionContraction F s
  let b := (iteratedPullbackIso p p s).hom ≫ pullback.fst p (s ≫ p)
  let w := actualPullbackUniversalOriginalSection F s
  let _ : IsIso (s ≫ p) := by rw [show s ≫ p = 𝟙 S from hs]; infer_instance
  let _ : IsIso b := by unfold b; infer_instance
  have ha : Away a w := by
    let B := pullback.fst q s ⁻¹ᵁ markingSupportComplement (pullback.diagonal p).ker
    let _ : IsIso (a ∣_ B) := actualPullbackUniversalSectionContraction_off_mark_isIso F s
    refine Away.of_restriction (f := a) (s := w) B ?_ inferInstance
    intro y hy
    exact fun h => hy ((actualPullbackUniversalOriginalSection_mem_support_iff F s y).mp h)
  have he : actualUniversalExpansionToOriginal F s = a ≫ b := Category.assoc _ _ _
  have hw : w ≫ b = s := by
    unfold w
    rw [← actualPullbackUniversalSectionContraction_mark, Category.assoc,
      show actualPullbackUniversalSectionContraction F s ≫ b =
        actualUniversalExpansionToOriginal F s from he.symm,
      actualUniversalExpansionToOriginal_mark]
  apply ha.restrict (𝟙 _) (inv b) (inv b).homeomorph.injective
  · rw [he, Category.assoc, IsIso.hom_inv_id, Category.id_comp, Category.comp_id]
  · exact (congrArg (· ≫ inv b) hw.symm).trans (by simp)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
