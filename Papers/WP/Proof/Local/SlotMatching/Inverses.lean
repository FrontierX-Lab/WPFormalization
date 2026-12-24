import Papers.WP.Proof.Local.SlotMatching.Forward
import Papers.WP.Proof.Local.SlotMatching.InverseLab

/-! Actual complete-data inverse checks. No cardinality equality replaces
the required maps, and no matching/root/edge factor is discarded. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.SlotMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.CarrierRecords WP.V5.CutEdgeReindex WP.Critical
variable {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)
  (lab:Fin k≃CarrierSide D c)(hE:∃i:Fin k,oppositeVertex D c lab i≠c)
  (hConnected:D.ConnectedWithin Finset.univ)
  (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
local notation "p"=>recovered D c lab hE
local notation "eE"=>edgeIndexEquiv D c lab hE hStar
local notation "I0"=>fullCutIsomorphism D c lab hE hConnected hStar

/-- EVERY original physical germ returns exactly, including both loop sides. -/
theorem lab_matching_lab :
    labOfMatching D c p (matchingOfLab D c lab hE hConnected hStar)=lab := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  have h:=complete_root_labels D c lab hE hStar i
  let q:=(labData p (genusData D c lab hE hConnected hStar)
    (cuspData D c lab hE hConnected hStar) i).val
  change ((eE) q.1,if (I0).flip ((eE).symm ((eE) q.1)) then q.2.rev else q.2)=(lab i).val
  rw [Equiv.symm_apply_apply]
  have hq:q=((edgeLab p) (rawLab p i).val.1,(rawLab p i).val.2):=rfl
  rw [hq]
  simpa only [edgeIndexEquiv,fullCutIsomorphism,Equiv.trans_apply,
    Equiv.symm_apply_apply,rawPhysicalHalfEdge] using h

end WP.V5.SlotMatching
