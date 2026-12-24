import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNodalOrbits
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreTraitComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableStabilityOpen

/-! Contraction of a disjoint regular moving point preserves the entire fibre. -/


noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre

open Clutch.Contract WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 Opposite
open SepTree.Cutting

local notation "k" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

def Fresh.at_regular (F : StableMarkedCurveFamily k g n)
    (a : k ⟶ F.prestable.curve) (ha : a ≫ F.prestable.projection = 𝟙 _)
    (h : ∀ i, a ≠ F.prestable.marks i) (hs : SmoothAt F.prestable.projection (a o)) :
    Fresh F where
  a := a
  sec := ha
  smooth := by
    let U := hs.choose
    let j := hs.choose_spec.choose
    have hj : IsOpenImmersion j := hs.choose_spec.choose_spec.choose
    let u := hs.choose_spec.choose_spec.choose_spec.choose
    have hu : j u = a o := hs.choose_spec.choose_spec.choose_spec.choose_spec.1
    have : SmoothOfRelativeDimension 1 (j ≫ F.prestable.projection) :=
      hs.choose_spec.choose_spec.choose_spec.choose_spec.2
    have : Smooth (j ≫ F.prestable.projection) := SmoothOfRelativeDimension.smooth 1 _
    have hU : Set.range a ⊆ Set.range j := by
      rintro _ ⟨w, rfl⟩
      rw [Subsingleton.elim w o]
      exact ⟨u, hu⟩
    exact ⟨U, j, IsOpenImmersion.lift j a hU, IsOpenImmersion.lift_fac j a hU⟩
  apart := by
    have := F.prestable.proper
    intro i
    rw [Set.disjoint_left]
    rintro _ hw ⟨z, rfl⟩
    exact avoid_mark F.prestable.projection a _ ha
      (F.prestable.section_eq i) (𝟙 k) (by simpa using h i) z hw

namespace Lift

variable {hr : 2 < 2 * g + n} {F : StableMarkedCurveFamily k g n} (B : Lift hr F)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
-- Fresh.data uses the same underlying curve as the old marked fibre.
theorem unchanged_regular (hs : SmoothAt F.prestable.projection (B.point o))
    (h : ∀ t, B.point ≠ F.prestable.marks t) : IsIso B.contract := by
  let G := (Fresh.at_regular F B.point B.section_eq h hs).family
  have : IsReduced G.prestable.curve := chart_reduced G
  have := noetherian G
  have : IsClosedImmersion B.point := stableMarked_section_isClosedImmersion G 0
  obtain ⟨i, hi, hi'⟩ := Away.section_at_mark G 0 B.contract B.away
  have H := B.point_fibre h i hi (stable_mark_dense G 0)
  obtain ⟨b, hb, hJ, hc⟩ := B.away.attach i hi _ _ H
  rw [Category.comp_id] at hb
  have he : B.point ≫ i = B.source.prestable.marks 0 := by
    rw [hJ.w, hb, Category.id_comp]
  have : Surjective i := by
    constructor
    intro x
    rcases (Set.eq_univ_iff_forall.mp hc x) with h' | ⟨z, rfl⟩
    · exact h'
    exact ⟨B.point z, congrArg (fun f : k ⟶ B.source.prestable.curve => f z) he⟩
  have : IsIso i := isIso_of_isClosedImmersion_of_surjective i
  rw [show B.contract = inv i from IsIso.eq_inv_of_hom_inv_id hi]
  infer_instance

end Lift

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
