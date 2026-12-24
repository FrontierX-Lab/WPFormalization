import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedCorner

/-! Closed strata of the stack of stable rational curves with five labelled sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves.FiveChart

open SelectedChart RationalGluing

local notation "C" => Spec (CommRingCat.of ℂ)
local notation "I" => Equiv.Perm (Fin 5)

variable {S T : Scheme.{0}} (p : S ⟶ C) (D : StableMarkedCurveFamily S 0 5)

private def push {X Y : Scheme.{0}} (e : ↥X ≃ₜ ↥Y)
    (A : IrreducibleComponent X) : IrreducibleComponent Y :=
  ⟨e '' A.val, A.property.1.image e e.continuous.continuousOn, by
    intro B hb ha
    have he := A.property.2 (hb.image e.symm e.symm.continuous.continuousOn)
      (show A.val ⊆ e.symm '' B from fun x hx => ⟨e x, ha ⟨x, hx, rfl⟩, e.symm_apply_apply _⟩)
    exact fun y hy => ⟨e.symm y, he ⟨y, hy, rfl⟩, e.apply_symm_apply _⟩⟩

theorem component_count {X Y : Scheme.{0}} (e : X ≅ Y) :
    Nat.card (IrreducibleComponent X) = Nat.card (IrreducibleComponent Y) := by
  let h := e.hom.homeomorph
  apply Nat.card_congr
  refine ⟨push h, push h.symm, ?_, ?_⟩
  · intro A
    apply Subtype.ext
    change h.symm '' (h '' A.val) = A.val
    rw [Set.image_image]
    simp
  · intro A
    apply Subtype.ext
    change h '' (h.symm '' A.val) = A.val
    rw [Set.image_image]
    simp

variable (Y : I → Over S) (e : ∀ π : I, (actualStableMarkedIsomorphismFppfSheaf D
  (cartesianStableFamily (corner ℂ π) p)).obj.RepresentableBy (Y π))

include e in
theorem factors_iff {L : Type} [Field L] [IsAlgClosed L]
    (y : Spec (CommRingCat.of L) ⟶ S) :
    Nat.card (IrreducibleComponent (pullback D.prestable.projection y)) = 3 ↔
      ∃ (π : I) (u : Spec (CommRingCat.of L) ⟶ (Y π).left), u ≫ (Y π).hom = y := by
  constructor
  · intro hc
    obtain ⟨π, ⟨k⟩⟩ := corner_classification ℂ (y ≫ p) D y hc
    let d : Over.mk y ⟶ Y π := (e π).homEquiv.symm
      ((actualStableMarkedIsomorphismSheaf_section _ _ y).symm
        (k ≫ ((cartesianStableFamilyComposition p y).app (corner ℂ π)).inv))
    exact ⟨π, d.left, Over.w d⟩
  rintro ⟨π, u, hu⟩
  let d : Over.mk y ⟶ Y π := Over.homMk u hu
  let k := (actualStableMarkedIsomorphismSheaf_section D
    (cartesianStableFamily (corner ℂ π) p) y) ((e π).homEquiv d)
  let a := k ≫ ((cartesianStableFamilyComposition p y).app (corner ℂ π)).hom ≫
    (corner_iso ℂ (y ≫ p) π).hom
  exact (component_count a.iso).trans (origin_three ℂ (y ≫ p))

end WP.AlgebraicGeometry.MarkedCurves.FiveChart
