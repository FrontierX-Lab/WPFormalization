import Papers.WP.Proof.Local.TwoRootJointMatching.Roundtrip

/-! Inject the genuine ordered physical labels into ONE joint nominal
universe by the proved two-root inverse. No Cartesian product of patterns. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.JointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.Stage1.TwoRootContraction
variable {n r k1 k2 : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components) (hcd : c≠d)
  (he : WP.V5.SlotQuotient.HasExterior (contractedCut D c d hcd) (contractedRoot D c d hcd))
  (hConn : D.ConnectedWithin Finset.univ)
  (hCover : ∀e : Fin r,∃b : Fin 2,D.edgeVertex (e,b)=c ∨ D.edgeVertex (e,b)=d)

/-- Full original genus/cusp/edge/germ data distinguish physical pairs. -/
theorem actual_joint_matching_injective :
    Function.Injective (fun L : (Fin k1≃CarrierSide D c)×(Fin k2≃CarrierSide D d)=>
      allJointMatchingOfLabs D c d hcd L.1 L.2 he hConn hCover):=by
  intro L Q h
  have hlabels:=congrArg (physicalLabels D c d) h
  simpa only [physical_labels_roundtrip] using hlabels

end WP.V5.Stage1.JointMatching
