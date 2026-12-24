import Papers.WP.Proof.AlgebraicGeometry.ActualOpenExpansionRestriction

/-! Over every test through the smooth locus, the contracted family is unchanged. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

namespace OpenExpansion

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)

open FreshMark
local notation "p" => F.prestable.projection
local notation "b" => base F
local notation "q" => pullback.snd p b

local notation "a" => NodalFreshMark.base F
local notation "r" => pullback.snd p a
variable {T : Scheme.{0}} (t : T ⟶ parameter F)
    (w : T ⟶ NodalFreshMark.parameter F) (hw : w ≫ inc F = t)

include hw in
theorem factors : ∃ u : pullback q t ⟶ pullback p a, u ≫ cart F = pullback.fst q t := by
  let h := pullback.fst q t
  let k := pullback.snd q t
  have e : (h ≫ pullback.fst p b) ≫ p = (k ≫ w) ≫ a := by
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      show h ≫ q = k ≫ t from pullback.condition, Category.assoc,
      Category.assoc]
    exact congrArg (k ≫ ·) ((congrArg (· ≫ b) hw.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (w ≫ ·) (inc_base F))))
  refine ⟨pullback.lift _ _ e, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, cart_fst, pullback.lift_fst]
  · rw [Category.assoc, cart_snd, ← Category.assoc, pullback.lift_snd,
      Category.assoc, hw, pullback.condition]

variable [IsLocallyNoetherian S] [S.IsSeparated]

attribute [local instance] proper noeth sep psep

local notation "d" => SectionExpansion.down (data F)
local notation "s" => SectionExpansion.projection (data F)

include hw in
theorem unchanged : IsIso (actualContractionBaseChange d q t) := by
  obtain ⟨u, hu⟩ := factors F t w hw
  have H := actualContractionBaseChange_isPullback d q t
  rw [← hu] at H
  have E := H.of_right' (IsPullback.of_hasPullback d (cart F))
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme)
    E (smooth_open_iso F)

include hw in
theorem smooth_square :
    IsPullback (pullback.fst s t ≫ toCurve F) (pullback.snd s t) p (t ≫ b) := by
  let z := actualContractionBaseChange d q t
  let _ : IsIso z := unchanged F t w hw
  have H : IsPullback (pullback.fst s t ≫ d) (pullback.snd s t) q t :=
    (IsPullback.of_hasPullback q t).of_iso' (asIso z) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by rw [asIso_hom, Iso.refl_hom, Category.comp_id]
          exact actualContractionBaseChange_fst _ _ _)
      (by rw [asIso_hom, Iso.refl_hom, Category.comp_id]
          exact actualContractionBaseChange_snd _ _ _)
      (by simp) (by simp)
  rw [toCurve, ← Category.assoc]
  exact H.paste_horiz (IsPullback.of_hasPullback p b)

end OpenExpansion

end WP.AlgebraicGeometry.MarkedCurves
