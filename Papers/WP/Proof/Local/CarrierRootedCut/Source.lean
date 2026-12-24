import Papers.WP.Proof.Local.CarrierRootedCut.Labellings
import Papers.WP.Proof.Local.CarrierPatternReconstruction.Source

/-! The inverse source descriptor is applied to the TRUE physical carrier
root. Star/coverage are produced. The original large-genus allocation
condition remains transparent; W2/g0 is not inferred from perimeter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.CarrierRootedCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation WP.V5.CarrierCut WP.V5.Local.CutSlot
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.CarrierRecords WP.V5.SourceSlotRealization
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Critical
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (l:SL2Lift (sourceDeck B.surface))
local instance sourceLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance sourceLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group) (SP:SupportingPieceClassics B hc)

theorem carrier_connected (Y:CarrierImage B hc SP) :
    (carrierDescriptor B hc l beta SP Y).ConnectedWithin Finset.univ :=
  cut_connected B hc l _ _ _ _ beta

theorem carrier_stable (Y:CarrierImage B hc SP) :
    ∀v,WP.Stable ((carrierDescriptor B hc l beta SP Y).genus v)
      ((carrierDescriptor B hc l beta SP Y).boundaryCount v) :=
  cut_stable B hc l _ _ _ _ beta

include hc l beta SP in
theorem carrier_euler (Y:CarrierImage B hc SP) (hCusps:B.cusps=n) (hBoundary:B.boundaries=0) :
    (∑v,(carrierDescriptor B hc l beta SP Y).genus v)+
      (boundaryCatalogue B (normalizedPiece B hc l SP Y)).card+1=
      B.genus+(carrierDescriptor B hc l beta SP Y).components :=
  cut_euler B hc l _ _ _ _ beta hCusps hBoundary

/-- A real source SlotPattern record of THIS actual geometric carrier cut.
Its original finite genera, cusp labels, BOTH loop germs, physical slot
lengths and one Jacobian are all kept. No weak T/orbitMem object is used. -/
theorem exists_actual_carrier_source_record (Y:CarrierImage B hc SP)
    (hCusps:B.cusps=n) (hBoundary:B.boundaries=0)
    (hLarge:(carrierDescriptor B hc l beta SP Y).genus (selectedRoot B hc l beta SP Y)+
      (carrierRootPiece B hc l beta SP Y).model.boundaries<B.genus) :
    let D:=carrierDescriptor B hc l beta SP Y
    let c:=selectedRoot B hc l beta SP Y
    let lab:=carrierSlotLabelling B hc l beta SP Y
    let hConnected:=carrier_connected B hc l beta SP Y
    let hStar:=carrier_root_star B hc l beta SP Y
    ∃he:∃i,oppositeVertex D c lab i≠c,
      Nonempty (MulticurveCutData.Isomorphism
        ((skeleton (recovered D c lab he)).cutData
          (genusData D c lab he hConnected hStar) (cuspData D c lab he hConnected hStar))
        (actualReindexed D c lab he hStar)) ∧
      (recovered D c lab he).AdmissibleAllocation B.genus n (D.genus c) (cuspCount D c)
        (blockGenus D c lab) (blockCusps D c lab) ∧
      (boundaryCatalogue B (normalizedPiece B hc l SP Y)).card=
        (carrierRootPiece B hc l beta SP Y).model.boundaries-(recovered D c lab he).selfPairs ∧
      D.components=1+(recovered D c lab he).exteriorCount ∧
      (∀i,rawPhysicalHalfEdge D c lab he hStar ((rawLab (recovered D c lab he) i).val)=(lab i).val) ∧
      (∀x:Fin (boundaryCatalogue B (normalizedPiece B hc l SP Y)).card→ℝ,∀i,
        (recovered D c lab he).slotLengths (fun e=>x (physicalEdgeEquiv D c lab he hStar e)) i=
          x (edgeOf D c lab i)) ∧
      (∀x:Fin (boundaryCatalogue B (normalizedPiece B hc l SP Y)).card→ℝ,
        (recovered D c lab he).twistJacobian (fun e=>x (physicalEdgeEquiv D c lab he hStar e))=∏e,x e) := by
  dsimp only
  obtain ⟨he,hIso,hAlloc,hEdges,hVertices,hSlots,hJac⟩:=exists_same_cut_source_record
    (carrierDescriptor B hc l beta SP Y) (selectedRoot B hc l beta SP Y)
    (carrierSlotLabelling B hc l beta SP Y) (carrier_connected B hc l beta SP Y)
    (carrier_root_star B hc l beta SP Y) B.genus (carrier_stable B hc l beta SP Y)
    (carrier_euler B hc l beta SP Y hCusps hBoundary) hLarge
  exact ⟨he,hIso,hAlloc,hEdges,hVertices,complete_root_labels _ _ _ he (carrier_root_star B hc l beta SP Y),hSlots,hJac⟩
end WP.V5.CarrierRootedCut
