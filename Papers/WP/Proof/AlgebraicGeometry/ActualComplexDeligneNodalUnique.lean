import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBridgeResolve

/-! Uniqueness of the lift with new mark over a node. -/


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

namespace Lift

variable {g n : ℕ} {hr : 2 < 2 * g + n} {F : StableMarkedCurveFamily k g n} (B : Lift hr F)

theorem resolve_node (hF : AtWorstNodal F.prestable.projection)
    (hs : ¬ SmoothAt F.prestable.projection (B.point o)) :
    Bridge.Resolved F.prestable.projection B.point B.contract (B.source.prestable.marks 0) := by
  have := F.prestable.proper
  have := noetherian F
  have := chart_reduced F
  have := stableMarked_section_isClosedImmersion B.source 0
  have := isClosedImmersion_of_comp_eq_id F.prestable.projection B.point B.section_eq
  have hG : PrestableFieldFibre (B.contract ≫ F.prestable.projection) g := by
    rw [B.over_base]
    exact B.A.family.prestable.geometricFibres ℂ B.x
  have hm : SmoothAt (B.contract ≫ F.prestable.projection) (B.source.prestable.marks 0 o) := by
    rw [B.over_base]
    exact Bridge.smooth_mark B.source 0
  exact Bridge.resolve hG hF rfl B.section_eq hm hs B.away B.point_line

theorem nodal_unique (B' : Lift hr F) (hF : AtWorstNodal F.prestable.projection)
    (hs : ¬ SmoothAt F.prestable.projection (B.point o)) (he : B.point = B'.point) :
    ∃! a : B.source ⟶ B'.source, a.iso.hom ≫ B'.contract = B.contract := by
  have := F.prestable.proper
  have := isClosedImmersion_of_comp_eq_id F.prestable.projection B.point B.section_eq
  have h := B.resolve_node hF hs
  have h' := B'.resolve_node hF (he ▸ hs)
  rw [← he] at h'
  obtain ⟨e, ⟨hc, hm⟩, hu⟩ := h.unique h' B.away
  have hv : e.hom ≫ B'.source.prestable.projection = B.source.prestable.projection := by
    rw [← B'.over_base, ← Category.assoc, hc, B.over_base]
  have ho : ∀ t, B.source.prestable.marks t ≫ e.hom = B'.source.prestable.marks t := by
    intro t
    cases t using Fin.cases with
    | zero => exact hm
    | succ t =>
      have hn : B'.point ≠ F.prestable.marks t := by
        intro h'
        exact hs ((he.trans h').symm ▸ Bridge.smooth_mark F t)
      symm
      apply B'.away
      · rw [B'.marks, Category.assoc, hc, B.marks]
      intro w
      rw [← Scheme.Hom.comp_apply, B'.marks]
      exact avoid_mark F.prestable.projection B'.point _ B'.section_eq
        (F.prestable.section_eq t) (𝟙 k) (by simpa using hn) w
  refine ⟨⟨e, hv, ho⟩, hc, ?_⟩
  intro b hb
  exact MarkedFamilyIso.ext_iso (hu b.iso ⟨hb, b.marks 0⟩)

end Lift

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
