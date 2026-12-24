import Papers.WP.Proof.Geometry.ActualPhysicalBoundary.NormalGeometry
import Papers.WP.Proof.Geometry.HyperbolicFreeConjugacy

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.PhysicalBoundary
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ δ ∈ s, ¬SimpleTrace B δ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon

/-- The actual intrinsic primitive projects ONCE to its original ambient
primitive free class. The real phase/reversal and preserved period are
proved sufficient by an explicit periodic-parameter homotopy. -/
theorem actual_primitive_projection_homotopy (c : (Q).model.curves.Primitive) :
    (primitiveLoop B ((Q).primitiveProjection c)).UnorientedFreelyHomotopic
      (ClosedLoop.postcompose (primitiveLoop (Q).model c)
        (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon)) := by
  let δ := (Q).primitiveProjection c
  let f := ClosedLoop.postcompose (primitiveLoop (Q).model c)
    (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon)
  obtain ⟨phase, reverse, hm⟩ := (Q).axis_map c
  cases reverse with
  | false =>
    change ∀ t, (Q).point (curveParam (Q).model c t) = curveParam B δ (phase + t) at hm
    apply Or.inl
    apply FreeLoops.freelyHomotopic_of_parameter_shift (curveParam B δ)
      (curveParam_lipschitz B δ).continuous (B.curves.length δ) phase (curveParam_periodic B δ)
      (primitiveLoop B δ) f (fun _ => rfl)
    intro t
    change (Q).point (curveParam (Q).model c ((t : ℝ) * (Q).model.curves.length c)) =
      curveParam B δ ((t : ℝ) * B.curves.length δ + phase)
    rw [hm, ← (Q).length_preserved c]
    congr 1
    ring
  | true =>
    change ∀ t, (Q).point (curveParam (Q).model c t) = curveParam B δ (phase - t) at hm
    apply Or.inr
    apply FreeLoops.freelyHomotopic_of_parameter_shift (curveParam B δ)
      (curveParam_lipschitz B δ).continuous (B.curves.length δ) (phase - B.curves.length δ)
      (curveParam_periodic B δ) (primitiveLoop B δ) f.reverse (fun _ => rfl)
    intro t
    change (Q).point (curveParam (Q).model c ((1 - (t : ℝ)) * (Q).model.curves.length c)) =
      curveParam B δ ((t : ℝ) * B.curves.length δ + (phase - B.curves.length δ))
    rw [hm, ← (Q).length_preserved c]
    congr 1
    ring

end WP.V5.Stage1.PhysicalBoundary
