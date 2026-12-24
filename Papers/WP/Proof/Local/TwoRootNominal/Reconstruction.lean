import Papers.WP.Proof.Local.TwoRootNominal.ActualColours
import Papers.WP.Proof.Local.SlotMatching.Inverses
import Papers.WP.Proof.Local.TwoRootContraction.Outside

/-! Complete original TWO-root nominal reconstruction. Old single-root
matching is applied only to finite auxiliary data, then both roots are truly
restored BEFORE any geometric or WP use. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.TwoRootNominal
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.SlotMatching WP.V5.Stage1.TwoRootSplit WP.V5.Stage1.TwoRootSplitFunctor
open WP.V5.Stage1.TwoRootContraction
variable {n r k1 k2 : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components) (hcd : c≠d)
  (labc : Fin k1≃CarrierSide D c) (labd : Fin k2≃CarrierSide D d)
  (he : WP.V5.SlotQuotient.HasExterior (contractedCut D c d hcd) (contractedRoot D c d hcd))
  (hConn : D.ConnectedWithin Finset.univ)
  (hCover : ∀e : Fin r,∃b : Fin 2,D.edgeVertex (e,b)=c ∨ D.edgeVertex (e,b)=d)
local notation "E"=>contractedCut D c d hcd
local notation "w"=>contractedRoot D c d hcd
local notation "L"=>combinedLab D c d hcd labc labd
local notation "p"=>twoRootPattern D c d hcd labc labd he

def contractedMatching : NominalMatching E w p:=
  matchingOfLab E w L (WP.V5.SlotQuotient.lab_exterior E w he L)
    (contracted_connected D c d hcd hConn) (contracted_all_edges_incident D c d hcd hCover)

local notation "M"=>contractedMatching D c d hcd labc labd he hConn hCover

/-- The complete physical labelling returns, not merely its cardinality. -/
theorem contracted_matching_lab : labOfMatching E w p M=L:=
  lab_matching_lab E w L (WP.V5.SlotQuotient.lab_exterior E w he L)
    (contracted_connected D c d hcd hConn) (contracted_all_edges_incident D c d hcd hCover)

/-- Every cusp retains its original root colour, independently of genera
and all outside cusp assignments in the normal nominal descriptor. -/
def originalCuspColours (i : Fin n) : Fin 2:=if D.cuspVertex i=c then 0 else 1

include hConn hCover in
theorem actual_matching_side_colour (q : CarrierSide E w) :
    nominalSideColour p M.1 M.2.1 M.2.2.1
      (rootSideEquiv M.2.2.2.val M.2.2.2.property q)=actualSideColour D c d hcd q:=by
  rw [matching_side_colour E w p M q,contracted_matching_lab]
  exact (actual_side_colour_slot D c d hcd labc labd q).symm

/-- This is an ACTUAL full original descriptor isomorphism to the
independent coloured source-pattern decoder: shared seams and BOTH original
root genera are retained. No reconstruction equation is a hypothesis. -/
def reconstructionIsomorphism : D.Isomorphism
    (nominalTwoCut p M.1 M.2.1 M.2.2.1 (D.genus c) (D.genus d) (originalCuspColours D c)):=
  (restoreIsomorphism D c d hcd).trans
    (splitIsomorphism M.2.2.2.val w (root p) M.2.2.2.property (D.genus c) (D.genus d)
      (actualSideColour D c d hcd) (nominalSideColour p M.1 M.2.1 M.2.2.1)
      (actualCuspColour D c d hcd) (fun i=>originalCuspColours D c i.val)
      (actual_matching_side_colour D c d hcd labc labd he hConn hCover)
      (by intro i;rfl))

theorem reconstruction_first_root :
    (reconstructionIsomorphism D c d hcd labc labd he hConn hCover).vertexEquiv c=Fin.castSucc (root p):=by
  change liftVertexEquiv M.2.2.2.val.vertexEquiv (restoreVertexEquiv d c)=_
  have hc : restoreVertexEquiv d c=Fin.castSucc w:=by
    simpa [contractedRoot] using restoreVertex_retained d ⟨c,hcd⟩
  rw [hc,liftVertexEquiv_castSucc,M.2.2.2.property]

theorem reconstruction_second_root :
    (reconstructionIsomorphism D c d hcd labc labd he hConn hCover).vertexEquiv d=Fin.last (Fintype.card (Vertex p)):=by
  change liftVertexEquiv M.2.2.2.val.vertexEquiv (restoreVertexEquiv d d)=_
  rw [restoreVertex_deleted]
  exact liftVertexEquiv_last M.2.2.2.val.vertexEquiv

include hConn hCover in
/-- Existential source-facing finite data: a genuine whole isomorphism and
both ordered roots. The target decoder has no original D argument. -/
theorem exists_coloured_nominal_reconstruction :
    ∃gen : Fin (Fintype.card (Vertex p))→ℕ,
    ∃cusps : Fin n→Fin (Fintype.card (Vertex p)),
    ∃e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
    ∃col : Fin n→Fin 2,
    ∃I : D.Isomorphism (nominalTwoCut p gen cusps e (D.genus c) (D.genus d) col),
      I.vertexEquiv c=Fin.castSucc (root p) ∧ I.vertexEquiv d=Fin.last (Fintype.card (Vertex p)):=by
  exact ⟨M.1,M.2.1,M.2.2.1,originalCuspColours D c,
    reconstructionIsomorphism D c d hcd labc labd he hConn hCover,
    reconstruction_first_root D c d hcd labc labd he hConn hCover,
    reconstruction_second_root D c d hcd labc labd he hConn hCover⟩

end WP.V5.Stage1.TwoRootNominal
