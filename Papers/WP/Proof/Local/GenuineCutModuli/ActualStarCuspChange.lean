import Papers.WP.Proof.Local.GenuineCutModuli.ActualPlacedCurveConjugacy
import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarPeripheralChange

/-! Geometric transfer of the parent cusp generator with all conjugators retained. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.RandomGeometry WP.V5.GenuineChildCut WP.V5.SourceCuspLabels
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CosetUnfolding WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.TrueCutRecording WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w z



variable {S : QuotientSurface.{u}} {p q r : PSL2}

private theorem star_compose_classes {b : DeckIsometry}
    (h : SameBoundaryDeckClass S b p)
    (k : SameBoundaryDeckClass S (pslToIsometryHom p) q) :
    SameBoundaryDeckClass S b q := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := k
  refine ⟨d * e,?_⟩
  rcases hd with hd|hd <;> rcases he with he|he
  · left; rw [hd,he,Subgroup.coe_mul]; group
  · right; rw [hd,he,Subgroup.coe_mul]; group
  · right; rw [hd,map_inv,he,map_inv,Subgroup.coe_mul]; group
  · left; rw [hd,map_inv,he,map_inv,Subgroup.coe_mul]; group

private theorem star_reverse_class (h : SameBoundaryDeckClass S (pslToIsometryHom p) q) :
    SameBoundaryDeckClass S (pslToIsometryHom q) p := by
  obtain ⟨d,hd|hd⟩ := h
  · refine ⟨d⁻¹,Or.inl ?_⟩
    rw [hd,Subgroup.coe_inv]; group
  · refine ⟨d⁻¹,Or.inr ?_⟩
    rw [map_inv,hd,map_inv,Subgroup.coe_inv]; group

theorem star_window_cusp_class {B : BorderedGeometry.{u, v}} (Q : IntrinsicPiece B)
    (hc : B.surface.domain = univ) (hi : (interior Q.model.surface.domain).Nonempty)
    (hp : ∀ z ∈ Q.model.surface.domain, Q.point (Q.model.surface.project z) = B.surface.project z)
    (h : SameBoundaryDeckClass B.surface (pslToIsometryHom p) q)
    (k : SameBoundaryDeckClass Q.model.surface (pslToIsometryHom q) r) :
    SameBoundaryDeckClass B.surface (pslToIsometryHom p) r := by
  apply star_compose_classes h
  obtain ⟨d,hd⟩ := k
  have he := placed_deck_mem hc Q 1 hi (by simpa only [one_smul] using hp) d
  simp only [map_one,one_mul,inv_one,mul_one] at he
  exact ⟨⟨d.val,he⟩,hd⟩

theorem star_cusp_from_native
    (h : SameBoundaryDeckClass S (pslToIsometryHom p) q)
    (k : ∃ t : sourceDeck S, q = t.val * r * t.val⁻¹ ∨ q = t.val * r⁻¹ * t.val⁻¹) :
    SameBoundaryDeckClass S (pslToIsometryHom r) p := by
  apply star_reverse_class
  apply star_compose_classes h
  obtain ⟨t,ht|ht⟩ := k
  · refine ⟨sourceDeckEquiv S t,Or.inl ?_⟩
    simp only [ht,map_mul,map_inv]; rfl
  · refine ⟨sourceDeckEquiv S t,Or.inr ?_⟩
    simp only [ht,map_mul,map_inv]; rfl

end WP.V5.Stage1.LiteralCutTransplant
