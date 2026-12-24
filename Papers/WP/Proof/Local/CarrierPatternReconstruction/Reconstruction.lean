import Papers.WP.Proof.Local.CarrierPatternReconstruction.Incidence

/-! SAME actual genus, cusp labels and edge orientation give a full cut
isomorphism to the recovered original source pattern. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped Classical BigOperators
namespace WP.V5.CarrierRecords
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)
  (hExterior : ∃i:Fin k,oppositeVertex D c lab i≠c)
  (hConnected:D.ConnectedWithin Finset.univ)
  (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)

def vertexIndexEquiv : Fin (Fintype.card (Vertex (recovered D c lab hExterior)))≃Fin D.components :=
  (vertexLab (recovered D c lab hExterior)).symm.trans
    (physicalVertexEquiv D c lab hExterior hConnected hStar)

def edgeIndexEquiv : Fin (Fintype.card (recovered D c lab hExterior).Edge)≃Fin r :=
  (edgeLab (recovered D c lab hExterior)).symm.trans (physicalEdgeEquiv D c lab hExterior hStar)

/-- Literal actual genera, pulled back along the COMPLETE vertex bijection. -/
def genusData : Fin (Fintype.card (Vertex (recovered D c lab hExterior)))→ℕ :=
  D.genus ∘ vertexIndexEquiv D c lab hExterior hConnected hStar

/-- Every original cusp label is retained individually. No multinomial or
unproved genus/cusp equality is inserted as a record field. -/
def cuspData : Fin n→Fin (Fintype.card (Vertex (recovered D c lab hExterior))) :=
  (vertexIndexEquiv D c lab hExterior hConnected hStar).symm ∘ D.cuspVertex

/-- Only the ACTUAL edge labels are changed to the recovered source order.
Vertices, actual genera and every original cusp assignment are unchanged. -/
def actualReindexed : MulticurveCutData n (Fintype.card (recovered D c lab hExterior).Edge) where
  components:=D.components
  genus:=D.genus
  cuspVertex:=D.cuspVertex
  edgeVertex q:=D.edgeVertex (edgeIndexEquiv D c lab hExterior hStar q.1,q.2)

/-- Full inverse reconstruction for the SAME cut descriptor. It does not
pick an unrelated orbit having isomorphic numerical tags. -/
def fullCutIsomorphism : MulticurveCutData.Isomorphism
    ((skeleton (recovered D c lab hExterior)).cutData
      (genusData D c lab hExterior hConnected hStar) (cuspData D c lab hExterior hConnected hStar))
    (actualReindexed D c lab hExterior hStar) where
  vertexEquiv:=vertexIndexEquiv D c lab hExterior hConnected hStar
  flip e:=rawFlip D c lab hExterior ((edgeLab (recovered D c lab hExterior)).symm e)
  genus_eq v:=rfl
  cusp_eq i:=(vertexIndexEquiv D c lab hExterior hConnected hStar).apply_symm_apply _
  edge_eq e b:=by
    change (physicalVertexEquiv D c lab hExterior hConnected hStar)
      ((vertexLab (recovered D c lab hExterior)).symm ((vertexLab (recovered D c lab hExterior))
        (rawVertex (recovered D c lab hExterior) ((edgeLab (recovered D c lab hExterior)).symm e,b))))=
      D.edgeVertex (physicalEdgeEquiv D c lab hExterior hStar ((edgeLab (recovered D c lab hExterior)).symm e),
        if rawFlip D c lab hExterior ((edgeLab (recovered D c lab hExterior)).symm e) then b.rev else b)
    rw [Equiv.symm_apply_apply]
    exact raw_physical_incidence D c lab hExterior hStar _ b

@[simp] theorem vertexIndexEquiv_root :
    vertexIndexEquiv D c lab hExterior hConnected hStar (root (recovered D c lab hExterior))=c := by
  unfold vertexIndexEquiv root
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

@[simp] theorem genusData_root :
    genusData D c lab hExterior hConnected hStar (root (recovered D c lab hExterior))=D.genus c := by
  change D.genus (vertexIndexEquiv D c lab hExterior hConnected hStar (root (recovered D c lab hExterior)))=D.genus c
  rw [vertexIndexEquiv_root]

/-- All labelled cusps return to the SAME actual vertex. -/
@[simp] theorem cuspData_actual (i:Fin n) :
    vertexIndexEquiv D c lab hExterior hConnected hStar (cuspData D c lab hExterior hConnected hStar i)=
      D.cuspVertex i :=
  (vertexIndexEquiv D c lab hExterior hConnected hStar).apply_symm_apply _

/-- All actual components are reconstructed; no isolated exterior or
positive-genus vertex can silently disappear from the source graph. -/
theorem fullCut_reconstruction : Nonempty (MulticurveCutData.Isomorphism
    ((skeleton (recovered D c lab hExterior)).cutData
      (genusData D c lab hExterior hConnected hStar) (cuspData D c lab hExterior hConnected hStar))
    (actualReindexed D c lab hExterior hStar)) :=
  ⟨fullCutIsomorphism D c lab hExterior hConnected hStar⟩
end WP.V5.CarrierRecords
