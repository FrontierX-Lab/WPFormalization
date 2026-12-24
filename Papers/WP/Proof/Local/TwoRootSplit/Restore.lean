import Papers.WP.Proof.Local.TwoRootSplit.Split

/-! Restore the ORIGINAL full finite descriptor, using separate actual
root colours for BOTH physical germs and cusp LABELS. No decoder/result field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.TwoRootSplit
open WP.External WP.V5.Local.CutSlot WP.V5.Stage1.TwoRootContraction
variable {n r : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components) (hcd : c≠d)

def actualSideColour (s : CarrierSide (contractedCut D c d hcd) (contractedRoot D c d hcd)) : Fin 2:=
  if D.edgeVertex s.val=c then 0 else 1

def actualCuspColour
    (i : {i : Fin n // (contractedCut D c d hcd).cuspVertex i=contractedRoot D c d hcd}) : Fin 2:=
  if D.cuspVertex i.val=c then 0 else 1

/-- Splitting the auxiliary descriptor has TWO original genera, the actual
coloured halfedges, and separately coloured original cusp labels. -/
def restoredCut : MulticurveCutData n r:=
  splitRoot (contractedCut D c d hcd) (contractedRoot D c d hcd) (D.genus c) (D.genus d)
    (actualSideColour D c d hcd) (actualCuspColour D c d hcd)

/-- Common endpoint reconstruction for every physical germ and every cusp. -/
theorem restore_coloured_vertex (v : Fin D.components) :
    restoreVertexEquiv d v=
      if contractVertex D c d hcd v=contractedRoot D c d hcd then
        if v=c then Fin.castSucc (contractedRoot D c d hcd) else Fin.last (D.components-1)
      else Fin.castSucc (contractVertex D c d hcd v):=by
  by_cases hvd : v=d
  · subst v
    simp [hcd.symm]
  · by_cases hvc : v=c
    · subst v
      simpa [contractedRoot] using restoreVertex_retained d ⟨c,hcd⟩
    · have hn : contractVertex D c d hcd v≠contractedRoot D c d hcd:=by
        intro hh
        exact ((contractVertex_eq_root_iff D c d hcd v).mp hh).elim hvc hvd
      rw [ite_eq_right hn]
      simpa only [contractVertex,collapse,dite_eq_right hvd] using restoreVertex_retained d ⟨v,hvd⟩

/-- Both original genera and every original exterior genus are recovered,
not the additive auxiliary genus used only for the partition device. -/
theorem restored_genus_eq (v : Fin D.components) :
    (restoredCut D c d hcd).genus (restoreVertexEquiv d v)=D.genus v:=by
  by_cases hvd : v=d
  · subst v
    simp [restoredCut,splitRoot,contractedCut]
  · rw [restoreVertex_retained d ⟨v,hvd⟩]
    by_cases hvc : v=c
    · subst v
      simp [restoredCut,splitRoot,contractedCut,contractedRoot]
    · have hn : retainedEnum d ⟨v,hvd⟩≠contractedRoot D c d hcd:=by
        intro hh
        exact hvc (congrArg Subtype.val ((retainedEnum d).injective hh))
      simpa [restoredCut,splitRoot,contractedCut,hn] using contractedCut_other_genus D c d hcd ⟨v,hvd⟩ hvc

/-- EVERY original cusp LABEL lands on its original restored vertex.
Only the total cusp count would be insufficient for this identity. -/
theorem restored_cusp_eq (i : Fin n) :
    restoreVertexEquiv d (D.cuspVertex i)=(restoredCut D c d hcd).cuspVertex i:=by
  have hp:=restore_coloured_vertex D c d hcd (D.cuspVertex i)
  by_cases hi : D.cuspVertex i=c
  · simpa [restoredCut,splitRoot,contractedCut,actualCuspColour,hi] using hp
  · simpa [restoredCut,splitRoot,contractedCut,actualCuspColour,hi] using hp

/-- EVERY physical edge endpoint is recovered with its original germ
orientation. Shared seams again join the TWO original roots. -/
theorem restored_edge_eq (e : Fin r×Fin 2) :
    restoreVertexEquiv d (D.edgeVertex e)=(restoredCut D c d hcd).edgeVertex e:=by
  have hp:=restore_coloured_vertex D c d hcd (D.edgeVertex e)
  by_cases hi : D.edgeVertex e=c
  · simpa [restoredCut,splitRoot,contractedCut,actualSideColour,hi] using hp
  · simpa [restoredCut,splitRoot,contractedCut,actualSideColour,hi] using hp

/-- Full original cut isomorphism: both genera, every cusp LABEL and every
original physical halfedge are reconstructed. No assumed inverse property. -/
def restoreIsomorphism : D.Isomorphism (restoredCut D c d hcd) where
  vertexEquiv:=restoreVertexEquiv d
  flip:=fun _=>false
  genus_eq:=restored_genus_eq D c d hcd
  cusp_eq:=restored_cusp_eq D c d hcd
  edge_eq:=fun e b=>by
    change restoreVertexEquiv d (D.edgeVertex (e,b))=(restoredCut D c d hcd).edgeVertex (e,b)
    exact restored_edge_eq D c d hcd (e,b)

end WP.V5.Stage1.TwoRootSplit
