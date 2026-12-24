import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarTransportCore
import Papers.WP.Proof.Local.GenuineCutModuli.PieceCoordinateChange
import Papers.WP.Proof.Local.BorderedSource.MarkedBorderedBoundary

/-! Transfer conjugacy in the piece group for cuffs and in the parent group for cusps. -/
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




theorem star_transport_cuff {Γ : SurfaceGroup} {V Z : BorderedGeometry.{u, v}}
    (C : CoreCoordinateRealization V.surface Γ) (E : CoreCoordinateRealization Z.surface Γ)
    (γ : V.curves.Primitive) (p : PSL2)
    (h : SameBoundaryDeckClass V.surface (V.curves.representative γ).deck.val
      (C.coordinate * p * C.coordinate⁻¹)) :
    SameBoundaryDeckClass Z.surface
      (Z.curves.representative (sameMarkedCorePrimitiveEquiv C E γ)).deck.val
      (E.coordinate * p * E.coordinate⁻¹) := by
  let a := C.markedAxisEquiv.symm (V.curves.representative γ)
  have ha : (V.curves.representative γ).deck.val =
      pslToIsometryHom (C.coordinate * (a.deck : PSL2) * C.coordinate⁻¹) :=
    congrArg (fun b => b.deck.val) (C.markedAxisEquiv.apply_symm_apply _).symm
  have h₀ : SameBoundaryDeckClass V.surface (V.curves.representative γ).deck.val
      (C.coordinate * (a.deck : PSL2) * C.coordinate⁻¹) :=
    ⟨1,Or.inl (by simpa using ha)⟩
  have hh := coreCoordinateChange_peripheral C C _ _ _ h₀ h
  apply marked_axis_same_boundary_deck (D := Z) E a p
  dsimp only at hh
  simp only [inv_mul_cancel,one_mul,inv_one,mul_one] at hh
  exact hh

theorem star_transport_cusp {S : QuotientSurface.{u}} {b : DeckIsometry} (d : sourceDeck S)
    (C p : PSL2) (h : SameBoundaryDeckClass S b (C * p * C⁻¹)) :
    SameBoundaryDeckClass S b (d.val * C * p * (d.val * C)⁻¹) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z * (sourceDeckEquiv S d)⁻¹,?_⟩
  have hd : (sourceDeckEquiv S d).val = pslToIsometryHom d.val := rfl
  rcases hz with hz|hz
  · left; simp only [hz,Subgroup.coe_mul,Subgroup.coe_inv,hd,map_mul,map_inv]; group
  · right; simp only [hz,Subgroup.coe_mul,Subgroup.coe_inv,hd,map_mul,map_inv]; group

end WP.V5.Stage1.LiteralCutTransplant
