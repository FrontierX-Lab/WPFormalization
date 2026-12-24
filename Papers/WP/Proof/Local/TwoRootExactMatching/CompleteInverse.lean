import Papers.WP.Proof.Local.TwoRootExactMatching.ContractLabels
import Papers.WP.Proof.Local.TwoRootExactMatching.ContractInjective

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.JointMatchingExact
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.SlotMatching WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.TwoRootSplit
open WP.V5.Stage1.TwoRootContraction WP.V5.Stage1.JointMatching
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)(hcd:c≠d)

include hcd in
/-- Reading both physical labels determines the WHOLE single combined
pattern, with shared seams and all outside blocks retained. -/
theorem normal_pattern_of_labels {p q:SlotPattern (k1+k2)}
    (M:NormalMatching D c d p)(N:NormalMatching D c d q)
    (h:physicalLabels D c d ⟨p,M⟩=physicalLabels D c d ⟨q,N⟩):p=q := by
  let E:=contractedCut D c d hcd
  let w:=contractedRoot D c d hcd
  have hL:labOfMatching E w p (normalContractMatching D c d hcd p M)=
      labOfMatching E w q (normalContractMatching D c d hcd q N):=
    (normalContract_lab D c d hcd p M).trans
      ((congrArg (fun L:(Fin k1≃CarrierSide D c)×(Fin k2≃CarrierSide D d)=>
        combinedLab D c d hcd L.1 L.2) h).trans
          (normalContract_lab D c d hcd q N).symm)
  calc
    p=toSlotPattern E w (labOfMatching E w p (normalContractMatching D c d hcd p M))
      (labOfMatching_exterior E w p (normalContractMatching D c d hcd p M)):=
        (labOfMatching_pattern E w p (normalContractMatching D c d hcd p M)).symm
    _=q:=by
      simpa only [hL] using labOfMatching_pattern E w q (normalContractMatching D c d hcd q N)

include hcd in
/-- Both original physical labels determine every actual joint matching.
The proof uses genuine one-root reconstruction and faithful contraction,
not an inequality between the two finite cardinalities. -/
theorem physicalLabels_injective
    (hCover:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c∨D.edgeVertex (e,b)=d):
    Function.Injective (physicalLabels (k1:=k1) (k2:=k2) D c d) := by
  rintro ⟨p,M⟩ ⟨q,N⟩ h
  have hp:=normal_pattern_of_labels D c d hcd M N h
  cases hp
  have hL:labOfMatching (contractedCut D c d hcd) (contractedRoot D c d hcd) p
      (normalContractMatching D c d hcd p M)=
    labOfMatching (contractedCut D c d hcd) (contractedRoot D c d hcd) p
      (normalContractMatching D c d hcd p N):=
    (normalContract_lab D c d hcd p M).trans
      ((congrArg (fun L:(Fin k1≃CarrierSide D c)×(Fin k2≃CarrierSide D d)=>
        combinedLab D c d hcd L.1 L.2) h).trans
          (normalContract_lab D c d hcd p N).symm)
  have hm:=labOfMatching_injective (contractedCut D c d hcd) (contractedRoot D c d hcd) p
    (contracted_all_edges_incident D c d hcd hCover) hL
  exact congrArg (Sigma.mk p) (normalContract_injective D c d hcd p hm)

variable (he:WP.V5.SlotQuotient.HasExterior (contractedCut D c d hcd) (contractedRoot D c d hcd))
 (hConn:D.ConnectedWithin Finset.univ)
 (hCover:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c∨D.edgeVertex (e,b)=d)

/-- The missing RIGHT inverse: every normal matching, not only the forward
image, is recovered from its complete ordered physical labels. -/
theorem joint_matching_roundtrip (M:Σp:SlotPattern (k1+k2),NormalMatching D c d p):
    allJointMatchingOfLabs D c d hcd (physicalLabels D c d M).1 (physicalLabels D c d M).2
      he hConn hCover=M := by
  apply physicalLabels_injective D c d hcd hCover
  exact physical_labels_roundtrip D c d hcd
    (physicalLabels D c d M).1 (physicalLabels D c d M).2 he hConn hCover

/-- Exact joint correspondence, including all genus/cusp/edge-order data,
with roots ordered and the two factorial actions kept distinct. -/
def completeJointMatchingEquiv:
    ((Fin k1≃CarrierSide D c)×(Fin k2≃CarrierSide D d))≃
      (Σp:SlotPattern (k1+k2),NormalMatching D c d p) where
  toFun L:=allJointMatchingOfLabs D c d hcd L.1 L.2 he hConn hCover
  invFun:=physicalLabels D c d
  left_inv L:=physical_labels_roundtrip D c d hcd L.1 L.2 he hConn hCover
  right_inv:=joint_matching_roundtrip D c d hcd he hConn hCover

end WP.V5.Stage1.JointMatchingExact
