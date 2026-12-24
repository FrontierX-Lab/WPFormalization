import Papers.WP.Proof.Local.TwoRootJointMatching.Labels
import Papers.WP.Proof.Local.TwoRootNominal.Reconstruction

/-! Every physical pair of complete slot labellings supplies normal joint
nominal data, with redundant root genus/unused cusp colour constrained by proof. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.JointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.SlotMatching WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.TwoRootSplit
open WP.V5.Stage1.TwoRootContraction
variable {n r k1 k2 : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components) (hcd : c≠d)
  (labc : Fin k1≃CarrierSide D c) (labd : Fin k2≃CarrierSide D d)
  (he : WP.V5.SlotQuotient.HasExterior (contractedCut D c d hcd) (contractedRoot D c d hcd))
  (hConn : D.ConnectedWithin Finset.univ)
  (hCover : ∀e : Fin r,∃b : Fin 2,D.edgeVertex (e,b)=c ∨ D.edgeVertex (e,b)=d)
local notation "E"=>contractedCut D c d hcd
local notation "w"=>contractedRoot D c d hcd
local notation "p"=>twoRootPattern D c d hcd labc labd he
local notation "M"=>contractedMatching D c d hcd labc labd he hConn hCover

theorem actual_auxiliary_root_genus : M.1 (root p)=D.genus c+D.genus d:=by
  have h:=M.2.2.2.val.genus_eq w
  change M.1 (M.2.2.2.val.vertexEquiv w)=(E).genus w at h
  rw [M.2.2.2.property] at h
  exact h.trans (contractedCut_root_genus D c d hcd)

theorem actual_unused_cusp_colour (i : Fin n) (hi : M.2.1 i≠root p) :
    originalCuspColours D c i=1:=by
  have hn : D.cuspVertex i≠c:=by
    intro hh
    apply hi
    have h:=M.2.2.2.val.cusp_eq i
    change M.2.2.2.val.vertexEquiv (contractVertex D c d hcd (D.cuspVertex i))=M.2.1 i at h
    rw [hh,contractVertex_left,M.2.2.2.property] at h
    exact h.symm
  simp [originalCuspColours,hn]

/-- Full normal two-root matching. All result equations come from genuine
reconstruction; no desired matching/cardinality/integral is assumed. -/
def jointMatchingOfLabs : NormalMatching D c d p:=
  ⟨M.1,M.2.1,M.2.2.1,originalCuspColours D c,
    reconstructionIsomorphism D c d hcd labc labd he hConn hCover,
    reconstruction_first_root D c d hcd labc labd he hConn hCover,
    reconstruction_second_root D c d hcd labc labd he hConn hCover,
    actual_auxiliary_root_genus D c d hcd labc labd he hConn hCover,
    actual_unused_cusp_colour D c d hcd labc labd he hConn hCover⟩

/-- Forward actual map into ONE joint pattern universe. -/
def allJointMatchingOfLabs : Σpp : SlotPattern (k1+k2),NormalMatching D c d pp:=
  ⟨p,jointMatchingOfLabs D c d hcd labc labd he hConn hCover⟩

end WP.V5.Stage1.JointMatching
