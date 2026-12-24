import Papers.WP.Proof.Local.TwoRootExactMatching.ContractedMatching

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.JointMatchingExact
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.SlotMatching WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.TwoRootSplit
open WP.V5.Stage1.TwoRootContraction WP.V5.Stage1.JointMatching
open WP.V5.Stage1.TwoRootSplitFunctor WP.V5.Stage1.TwoRootSkeleton
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)(hcd:c≠d)
 (p:SlotPattern (k1+k2))(M:NormalMatching D c d p)

/-- Every physical germ is retained under contraction of the matching. -/
theorem normalContract_halfEdge (q:Fin r×Fin 2):
    (normalContractMatching D c d hcd p M).2.2.2.val.halfEdgeEquiv q=
      M.2.2.2.2.val.halfEdgeEquiv q := by
  rcases M with ⟨gen,cs,e,col,I,h0,h1,hgen,hUnused⟩
  change (q.1,if I.flip q.1 ^^ false then q.2.rev else q.2)=
    (q.1,if I.flip q.1 then q.2.rev else q.2)
  cases I.flip q.1 <;> rfl

/-- The physical germ of each independent nominal slot is unchanged. -/
theorem normalContract_nominal_germ (i:Fin (k1+k2)):
    (nominalLab p (normalContractMatching D c d hcd p M).1
      (normalContractMatching D c d hcd p M).2.1
      (normalContractMatching D c d hcd p M).2.2.1 i).val=
    (nominalLab p M.1 M.2.1 M.2.2.1 i).val := by
  rcases M with ⟨gen,cs,e,col,I,h0,h1,hgen,hUnused⟩
  rfl

/-- Ordinary concatenation transport, with no dependent matching data. -/
theorem combined_transport {X:Type*}(phi:Fin r×Fin 2→X)
    (L0:Fin k1≃CarrierSide D c)(L1:Fin k2≃CarrierSide D d)
    (target:Fin (k1+k2)→X)
    (h0:∀a,phi (L0 a).val=target (Fin.castAdd k2 a))
    (h1:∀b,phi (L1 b).val=target (Fin.natAdd k1 b))(i:Fin (k1+k2)):
    phi (combinedLab D c d hcd L0 L1 i).val=target i := by
  refine Fin.addCases (fun a=>?_) (fun b=>?_) i
  · rw [combinedLab_left_germ]
    exact h0 a
  · rw [combinedLab_right_germ]
    exact h1 b

/-- The original two-root matching transports the concatenated slots. -/
theorem joint_combined_transport (i:Fin (k1+k2)):
    M.2.2.2.2.val.halfEdgeEquiv
      (combinedLab D c d hcd (firstPhysicalLab D c d p M) (secondPhysicalLab D c d p M) i).val=
    (nominalLab p M.1 M.2.1 M.2.2.1 i).val := by
  apply combined_transport D c d hcd M.2.2.2.2.val.halfEdgeEquiv
    (firstPhysicalLab D c d p M) (secondPhysicalLab D c d p M)
    (fun t=>(nominalLab p M.1 M.2.1 M.2.2.1 t).val) ?_ ?_ i
  · intro a
    have ht:=firstPhysicalLab_transport D c d p M a
    have hh:=congrArg Subtype.val ht
    exact hh
  · intro b
    have ht:=secondPhysicalLab_transport D c d p M b
    have hh:=congrArg Subtype.val ht
    exact hh

/-- The complete ordered joint slots transport each original physical germ. -/
theorem normalContract_transport (i:Fin (k1+k2)):
    (normalContractMatching D c d hcd p M).2.2.2.val.halfEdgeEquiv
      (combinedLab D c d hcd (firstPhysicalLab D c d p M) (secondPhysicalLab D c d p M) i).val=
    (nominalLab p (normalContractMatching D c d hcd p M).1
      (normalContractMatching D c d hcd p M).2.1
      (normalContractMatching D c d hcd p M).2.2.1 i).val := by
  exact (normalContract_halfEdge D c d hcd p M _).trans
    ((joint_combined_transport D c d hcd p M i).trans
      (normalContract_nominal_germ D c d hcd p M i).symm)

/-- Contracted one-root slots are exactly the concatenation of the two
original ordered physical labellings, including both germs of shared seams. -/
theorem normalContract_lab:
    labOfMatching (contractedCut D c d hcd) (contractedRoot D c d hcd) p
      (normalContractMatching D c d hcd p M)=
    combinedLab D c d hcd (firstPhysicalLab D c d p M) (secondPhysicalLab D c d p M) := by
  apply Equiv.ext
  intro i
  apply (rootSideEquiv (normalContractMatching D c d hcd p M).2.2.2.val
    (normalContractMatching D c d hcd p M).2.2.2.property).injective
  rw [matching_lab_transport]
  apply Subtype.ext
  exact (normalContract_transport D c d hcd p M i).symm

end WP.V5.Stage1.JointMatchingExact
