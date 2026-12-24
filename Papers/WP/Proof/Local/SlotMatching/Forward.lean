import Papers.WP.Proof.Local.SlotMatching.Objects

/-! Construct the actual source matching from the COMPLETE physical slot
labelling of the SAME descriptor, not an alternate cut record. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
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
local notation "eV"=>vertexIndexEquiv D c lab hE hConnected hStar
local notation "eE"=>edgeIndexEquiv D c lab hE hStar
local notation "I0"=>fullCutIsomorphism D c lab hE hConnected hStar
local notation "Q"=>CutSkeleton.cutData (skeleton p)
  (genusData D c lab hE hConnected hStar) (cuspData D c lab hE hConnected hStar)

/-- Invert the complete reconstruction, including its ACTUAL edge order. -/
def forwardIsomorphism : D.Isomorphism (edgePullback (Q) (eE).symm) where
  vertexEquiv:=(I0).vertexEquiv.symm
  flip f:=(I0).flip ((eE).symm f)
  genus_eq v:=(I0).symm.genus_eq v
  cusp_eq i:=(I0).symm.cusp_eq i
  edge_eq f b:=by
    have h:=(I0).symm.edge_eq ((eE).symm f) b
    change (I0).vertexEquiv.symm (D.edgeVertex (eE ((eE).symm f),b))=
      (Q).edgeVertex ((eE).symm f,if (I0).flip ((eE).symm f) then b.rev else b) at h
    rw [Equiv.apply_symm_apply] at h
    exact h

theorem forwardIsomorphism_root :
    (forwardIsomorphism D c lab hE hConnected hStar).vertexEquiv c=root p := by
  apply (eV).injective
  exact ((eV).apply_symm_apply c).trans
    (vertexIndexEquiv_root D c lab hE hConnected hStar).symm

/-- An original actual slot labelling supplies a genuine nominal matching,
with EVERY original cusp and genus transported by a proved bijection. -/
def matchingOfLab : NominalMatching D c p :=
  ⟨genusData D c lab hE hConnected hStar,cuspData D c lab hE hConnected hStar,
    (eE).symm,forwardIsomorphism D c lab hE hConnected hStar,
    forwardIsomorphism_root D c lab hE hConnected hStar⟩

end WP.V5.SlotMatching
