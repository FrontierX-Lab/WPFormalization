import Papers.WP.Proof.Critical.ActualNonsimpleSupport.FullFilling

/-! Full existential conclusions for the already constructed SAME nonsimple
support. All original data, formal perimeter/physical area, companions and
literal filling are retained. Ordinary coherent-lift choice is internal to
the proof; no desired geometric conclusion is a premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.NonsimpleArea
open Set WP.V5.Local WP.V5.Local.Joint
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortSingleCurveMinimalityGeometry WP.V5.Stage1.PrimitiveNetwork

/-- Complete original piece record, SAME-piece region/boundary and the exact
singleton SupportingPieceData.minimal clause, with the SAME native primitive
projection, entire interior trace and literal whole-complement filling. -/
theorem exists_single_curve_piece_fullFilling
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (γ : B.curves.Primitive) (hns : ¬SimpleTrace B γ) :
    ∃ d : SingleCurvePieceData B γ,
      IntrinsicRegionData B d.piece ∧
      IntrinsicBoundaryData B d.piece ∧
      (∀ Q : IntrinsicPiece B, IntrinsicRegionData B Q → IntrinsicBoundaryData B Q →
        (∀ δ ∈ ({γ} : Finset B.curves.Primitive),
          B.curves.trace δ ⊆ Q.point '' intrinsicInterior Q.model) →
        d.piece.point '' intrinsicInterior d.piece.model ⊆
          Q.point '' intrinsicInterior Q.model) ∧
      ∃ β : d.piece.model.curves.Primitive,
        d.piece.primitiveProjection β = γ ∧
        d.piece.model.curves.trace β ⊆ intrinsicInterior d.piece.model ∧
        FullFilling d.piece.model d.piece.boundary β := by
  let l := CoherentLift.chosenSourceLift B.surface
  refine ⟨actualSingleCurvePieceData B hc l γ hns,
    (actualNonsimpleSupport B hc l γ hns).region,
    (actualNonsimpleSupport B hc l γ hns).boundary,
    (actualNonsimpleSupport B hc l γ hns).minimal, ?_⟩
  exact PrimitiveFilling.actual_nonsimple_support_fills_clause B hc l γ hns

/-- One original normal family, with its complete original filling/minimality
records and region/boundary companions on EVERY identical selected piece. -/
theorem exists_original_single_curve_family_fullFilling
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) :
    ∃ S : SingleCurvePieceClassics A,
      FullSingleCurveFillingClassics A AC.complete_domain S ∧
      SingleCurveMinimalityClassics A AC.complete_domain S ∧
      ∀ g n (hg : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
        (γ : H.Primitive g n X) (hns : ¬H.simple γ),
        IntrinsicRegionData (A.model g n X) (S.piece g n hg X γ hns).piece ∧
        IntrinsicBoundaryData (A.model g n X) (S.piece g n hg X γ hns).piece := by
  refine ⟨originalSingleCurvePieces A T AC, originalSingleCurveFullFilling A T AC,
    originalSingleCurvePieces_minimality A T AC, ?_⟩
  intro g n hg X γ hns
  exact ⟨originalSingleCurvePieces_region A T AC g n hg X γ hns,
    originalSingleCurvePieces_boundary A T AC g n hg X γ hns⟩

end WP.V5.Stage1.NonsimpleArea
