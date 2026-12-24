import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockRead

/-! The physical child comparison holds for every fixed parent. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier WP.V5.Local.Statements
namespace Trinion.Stock

theorem compares (S : Fixed) : Compares S := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  constructor
  · intro w K u j U _
    obtain ⟨P,M,h⟩ := parent K U
    let C := (exists_chart P.val).some
    exact ⟨P,Aligned.out (V := LengthView.one) (pr := Prod.snd) l K U M P.val h C
      ((K.selected P).outer C).words (fun O => (K.selected P).outerRim O (u P))
      (fun _ => funext (K.selected_axis P))⟩
  · intro w K u j m U _
    obtain ⟨P,M,h⟩ := parent K U
    let C := (exists_chart P.val).some
    exact ⟨P,Aligned.out (V := LengthView.two) (pr := id) l K U M P.val h C
      ((K.selected P).inner C).words (fun O => (K.selected P).innerRim O (u P))
      (fun _ => funext (K.selected_axis P))⟩

end Trinion.Stock
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
