import Papers.WP.Proof.Local.NativeRootBudget.Nonzero
import Papers.WP.Proof.Local.CarrierRootAutomorphisms.Automorphisms
import Papers.WP.Proof.Local.CarrierPatternReconstruction.Source

/-! Every contributing TRUE star record has the universal root/edge budget,
and sufficiently large ACTUAL ambient genus supplies the source allocation
and genuine root-fixation conditions. No desired type or root bound is a
new source assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.NativeRootBudget
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.CutSlot WP.V5.Local.SupportConjugation
open WP.V5.BoundedCodes WP.V5.CutFullSupport WP.V5.CutSupport WP.V5.CarrierRecords
open WP.V5.SourceSlotRealization WP.V5.CarrierRootAut WP.Critical
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance sourceDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance sourceFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
  (R:ℝ) (hR:0≤R) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f)
  (q:StarRecord B hc l beta) (hn:starFibre B hc l beta h R j f q≠0)
local notation "kappa"=>WP.V5.CarrierRootedCut.nativeEdges B hc l q.catalogue
local notation "hi"=>WP.V5.CarrierRootedCut.nativeEdges_injective B hc l q.catalogue
local notation "hS"=>WP.V5.CarrierRootedCut.nativeEdges_simple B hc l q.catalogue q.simple
local notation "hD"=>WP.V5.CarrierRootedCut.nativeEdges_disjoint B hc l q.catalogue q.disjoint
local notation "D"=>recordDescriptor B hc l q.catalogue q.simple q.disjoint beta
local notation "Q"=>recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root

include hR hf hn in
theorem nonzero_star_legitimate : legitimateRoot (D) (rootCap R j) q.root := by
  have he:=componentCoreGroup_eq_source B hc h l kappa hi hS hD beta q.root
  have hne:WP.V5.ActualSupportFunctor.actualFibre R j f
      (actualComponentCoreGroup B hc h l kappa hi hS hD beta q.root)≠0:=by
    rw [he]
    exact hn
  exact ⟨q.allIncident,nonzero_component_type_bound B hc h l kappa hi hS hD beta q.root R hR j f hf hne⟩

include hR hf hn in
/-- Only R,j determine the edge count of ANY contributing actual star
record. In particular neither cusp count nor ambient genus enters it. -/
theorem nonzero_star_edge_count : q.catalogue.card≤rootCap R j+2 := by
  have hcap:=(nonzero_star_legitimate B hc h l beta R hR j f hf q hn).2
  have hr:=edge_count_le_boundaryCount q.root q.allIncident
  omega

/-- Both germs of every actual loop remain in the complete physical slot
labelling of this same root. -/
def starSlotLabelling : Fin (Q).model.boundaries≃CarrierSide (D) q.root:=
  halfSideEquiv B hc l kappa hi hS hD beta q.root

include hR hf hn in
theorem nonzero_star_strong_root_range (hLarge:rootCap R j+2<B.genus) :
    2*(D).genus q.root+(Q).model.boundaries<B.genus := by
  have hcap:=(nonzero_star_legitimate B hc h l beta R hR j f hf q hn).2
  have hbc:=sourceBoundaryCount B hc l kappa hi hS hD beta q.root
  change (D).boundaryCount q.root=(Q).model.cusps+(Q).model.boundaries at hbc
  omega

include hR hf hn in
/-- Correct source root rigidity is PRODUCED from actual window complexity;
it never uses the invalid h+k<g root-exchange criterion. -/
theorem nonzero_star_root_fixed (hCusps:B.cusps=n) (hBoundary:B.boundaries=0)
    (hLarge:rootCap R j+2<B.genus) (a:(D).Isomorphism (D)) :
    a.vertexEquiv q.root=q.root :=
  automorphism_root_fixed (D) q.root (starSlotLabelling B hc l beta q) q.allIncident
    (cut_connected B hc l kappa hi hS hD beta) B.genus
    (cut_euler B hc l kappa hi hS hD beta hCusps hBoundary)
    (nonzero_star_strong_root_range B hc h l beta R hR j f hf q hn hLarge) a

include hR hf hn in
/-- The original SAME-record source SlotPattern allocation now follows
from actual NN activity and one R,j-only ambient threshold. The entire
physical slot vector and one twist Jacobian are retained. -/
theorem nonzero_star_source_allocation (hCusps:B.cusps=n) (hBoundary:B.boundaries=0)
    (hLarge:rootCap R j+2<B.genus) :
    let lab:=starSlotLabelling B hc l beta q
    let hConnected:=cut_connected B hc l kappa hi hS hD beta
    ∃he:∃i,oppositeVertex (D) q.root lab i≠q.root,
      Nonempty (MulticurveCutData.Isomorphism
        ((skeleton (recovered (D) q.root lab he)).cutData
          (genusData (D) q.root lab he hConnected q.allIncident)
          (cuspData (D) q.root lab he hConnected q.allIncident))
        (actualReindexed (D) q.root lab he q.allIncident)) ∧
      (recovered (D) q.root lab he).AdmissibleAllocation B.genus n ((D).genus q.root)
        (cuspCount (D) q.root) (blockGenus (D) q.root lab) (blockCusps (D) q.root lab) ∧
      q.catalogue.card=(Q).model.boundaries-(recovered (D) q.root lab he).selfPairs ∧
      (D).components=1+(recovered (D) q.root lab he).exteriorCount ∧
      (∀x:Fin q.catalogue.card→ℝ,∀i,
        (recovered (D) q.root lab he).slotLengths (fun e=>x (physicalEdgeEquiv (D) q.root lab he q.allIncident e)) i=
          x (edgeOf (D) q.root lab i)) ∧
      (∀x:Fin q.catalogue.card→ℝ,
        (recovered (D) q.root lab he).twistJacobian
          (fun e=>x (physicalEdgeEquiv (D) q.root lab he q.allIncident e))=∏e,x e) := by
  have hstrong:=nonzero_star_strong_root_range B hc h l beta R hR j f hf q hn hLarge
  have hweak:(D).genus q.root+(Q).model.boundaries<B.genus:=by omega
  exact exists_same_cut_source_record (D) q.root (starSlotLabelling B hc l beta q)
    (cut_connected B hc l kappa hi hS hD beta) q.allIncident B.genus
    (cut_stable B hc l kappa hi hS hD beta)
    (cut_euler B hc l kappa hi hS hD beta hCusps hBoundary) hweak

include hR hf in
/-- The universal topology cutoff is now free: every omitted actual NN
term is PROVED zero. This does not assume the desired bound on records. -/
theorem starFibre_eq_universal_cutoff :
    starFibre B hc l beta h R j f q=
      if legitimateRoot (D) (rootCap R j) q.root then starFibre B hc l beta h R j f q else 0 := by
  by_cases he:legitimateRoot (D) (rootCap R j) q.root
  · exact (ite_eq_left he).symm
  · have hz:starFibre B hc l beta h R j f q=0:=by
      by_contra hnonzero
      exact he (nonzero_star_legitimate B hc h l beta R hR j f hf q hnonzero)
    rw [hz,ite_eq_right he]

include hR hf in
/-- The edge cutoff too is a proved zero-term identity, uniform in the
ambient genus, number of cusps and particular surface. -/
theorem starFibre_eq_universal_edge_cutoff :
    starFibre B hc l beta h R j f q=
      if q.catalogue.card≤rootCap R j+2 then starFibre B hc l beta h R j f q else 0 := by
  by_cases he:q.catalogue.card≤rootCap R j+2
  · exact (ite_eq_left he).symm
  · have hz:starFibre B hc l beta h R j f q=0:=by
      by_contra hnonzero
      exact he (nonzero_star_edge_count B hc h l beta R hR j f hf q hnonzero)
    rw [hz,ite_eq_right he]

include hR hf in
/-- A complete pointwise component of W7: the ORIGINAL physical carrier
NN sum is the global sum of SAME actual star records with a uniform R,j-only
root-complexity cutoff. No bound/record realization is an added hypothesis. -/
theorem physical_carrier_sum_uniform_root_cutoff (SP:SupportingPieceClassics B hc) :
    (∑'Y:CarrierImage B hc SP,physicalCarrierFibre B hc h SP R j f Y)=
      ∑'q:StarRecord B hc l beta,
        if legitimateRoot (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta)
          (rootCap R j) q.root then starFibre B hc l beta h R j f q else 0 := by
  rw [tsum_physical_carriers_eq_star_records B hc h l beta SP R hR j f hf]
  apply tsum_congr
  intro q
  exact starFibre_eq_universal_cutoff B hc h l beta R hR j f hf q

end WP.V5.NativeRootBudget
