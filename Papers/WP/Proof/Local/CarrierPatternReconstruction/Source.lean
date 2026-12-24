import Papers.WP.Proof.Local.CarrierPatternReconstruction.Physical
import Papers.WP.Proof.Local.CutSlot.MirzakhaniCut

/-! Complete SAME-cut inverse descriptor, with all original physical labels.
This is not a global geometric carrier/gluing-record or WP naturality theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped Classical BigOperators
universe u v w z
namespace WP.V5.CarrierRecords
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical

/-- Original large-genus proviso produces the full exterior record of THIS
actual descriptor. No alternate multicurve orbit or desired record field is
assumed. The physical edges, whole genera/cusp allocation and twist periods
all belong to the SAME D. -/
theorem exists_same_cut_source_record {n r k:ℕ} (D:MulticurveCutData n r)
    (c:Fin D.components) (lab:Fin k≃CarrierSide D c)
    (hConnected:D.ConnectedWithin Finset.univ)
    (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
    (g:ℕ) (hStable:∀v:Fin D.components,WP.Stable (D.genus v) (D.boundaryCount v))
    (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
    (hLarge:D.genus c+k<g) :
    ∃he:∃i:Fin k,oppositeVertex D c lab i≠c,
      Nonempty (MulticurveCutData.Isomorphism
        ((skeleton (recovered D c lab he)).cutData
          (genusData D c lab he hConnected hStar) (cuspData D c lab he hConnected hStar))
        (actualReindexed D c lab he hStar)) ∧
      (recovered D c lab he).AdmissibleAllocation g n (D.genus c) (cuspCount D c)
        (CutSlot.blockGenus D c lab) (CutSlot.blockCusps D c lab) ∧
      r=k-(recovered D c lab he).selfPairs ∧
      D.components=1+(recovered D c lab he).exteriorCount ∧
      (∀x:Fin r→ℝ,∀i:Fin k,(recovered D c lab he).slotLengths
        (fun e=>x (physicalEdgeEquiv D c lab he hStar e)) i=x (edgeOf D c lab i)) ∧
      (∀x:Fin r→ℝ,(recovered D c lab he).twistJacobian
        (fun e=>x (physicalEdgeEquiv D c lab he hStar e))=∏e:Fin r,x e) := by
  obtain ⟨he,ha⟩:=exists_recovered_admissible D c lab hConnected hStar g hStable hEuler hLarge
  exact ⟨he,fullCut_reconstruction D c lab he hConnected hStar,ha,
    physical_edge_count D c lab he hStar,physical_vertex_count D c lab he hConnected hStar,
    physical_slot_lengths D c lab he hStar,physical_twistJacobian D c lab he hStar⟩

/-- Literal CURRENT orbit cut, without cut_realizes or a replacement orbit.
The geometric producer of all-edge-star is kept separate and explicit; this
adapter does not pretend arbitrary weak cuts satisfy it. -/
theorem actual_orbit_same_cut_source_record {P:WP.PsiTheory}
    {G:WeilPeterssonGeometry.{u,v} P} {H:HyperbolicCurveGeometry.{u,v,w} G}
    (T:MulticurveTopology.{u,v,w,z} G H) {g n r k:ℕ} (o:T.Orbit g n r)
    (c:Fin (T.cut o).components) (lab:Fin k≃CarrierSide (T.cut o) c)
    (hStar:∀e:Fin r,∃b:Fin 2,(T.cut o).edgeVertex (e,b)=c)
    (hLarge:(T.cut o).genus c+k<g) :
    ∃he:∃i:Fin k,oppositeVertex (T.cut o) c lab i≠c,
      Nonempty (MulticurveCutData.Isomorphism
        ((skeleton (recovered (T.cut o) c lab he)).cutData
          (genusData (T.cut o) c lab he (T.cut_connected o) hStar)
          (cuspData (T.cut o) c lab he (T.cut_connected o) hStar))
        (actualReindexed (T.cut o) c lab he hStar)) ∧
      (recovered (T.cut o) c lab he).AdmissibleAllocation g n ((T.cut o).genus c) (cuspCount (T.cut o) c)
        (CutSlot.blockGenus (T.cut o) c lab) (CutSlot.blockCusps (T.cut o) c lab) ∧
      r=k-(recovered (T.cut o) c lab he).selfPairs ∧
      (T.cut o).components=1+(recovered (T.cut o) c lab he).exteriorCount ∧
      (∀x:Fin r→ℝ,∀i:Fin k,(recovered (T.cut o) c lab he).slotLengths
        (fun e=>x (physicalEdgeEquiv (T.cut o) c lab he hStar e)) i=x (edgeOf (T.cut o) c lab i)) ∧
      (∀x:Fin r→ℝ,(recovered (T.cut o) c lab he).twistJacobian
        (fun e=>x (physicalEdgeEquiv (T.cut o) c lab he hStar e))=∏e:Fin r,x e) :=
  exists_same_cut_source_record (T.cut o) c lab (T.cut_connected o) hStar g (T.cut_stable o)
    (T.cut_euler o) hLarge
end WP.V5.CarrierRecords
