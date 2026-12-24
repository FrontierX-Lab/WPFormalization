import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyAll
import Papers.WP.Proof.Local.FullTwoCarrierMatching.ExteriorAlternative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
open WP.V5.Stage1.JointMatching WP.V5.Stage1.JointMatchingExact
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)(hcd:c≠d)

/-- The complete pattern inventory: the original nonempty-exterior records
AND the genuine empty-exterior records, with both original roots ordered. -/
abbrev AllJointCode:Type:=
  (Σp:SlotPattern (k1+k2),NormalMatching D c d p)⊕
    (Σp:EmptyPatternIndex (k1+k2),EmptyMatching D c d p.val p.property)

def allCodePhysical (a:AllJointCode (k1:=k1) (k2:=k2) D c d):
    (Fin k1≃CarrierSide D c)×(Fin k2≃CarrierSide D d):=
  match a with
  | Sum.inl a=>physicalLabels D c d a
  | Sum.inr a=>(emptyMatchingPhysical D c d hcd a).val

variable (hCover:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c∨D.edgeVertex (e,b)=d)
include hCover in
/-- All complete pattern records are distinguished by their actual physical
labels. Cross-branch disjointness is proved from the complete descriptor. -/
theorem allCodePhysical_injective:Function.Injective
    (allCodePhysical (k1:=k1) (k2:=k2) D c d hcd):=by
  rintro (M|M) (N|N) h
  · exact congrArg Sum.inl (physicalLabels_injective D c d hcd hCover h)
  · exact False.elim (exterior_matching_not_two_roots D c d hcd M.1 M.2
      (emptyMatching_all_roots D c d N.1.val N.1.property N.2))
  · exact False.elim (exterior_matching_not_two_roots D c d hcd N.1 N.2
      (emptyMatching_all_roots D c d M.1.val M.1.property M.2))
  · exact congrArg Sum.inr (emptyMatchingPhysical_injective D c d hcd (Subtype.ext h))

variable (hc:D.ConnectedWithin Finset.univ)
include hc hCover in
/-- Every physical pair has exactly one genuine branch: no outside vertex
uses b=0; an outside vertex uses the original nonempty-exterior decoder. -/
theorem allCodePhysical_surjective:Function.Surjective
    (allCodePhysical (k1:=k1) (k2:=k2) D c d hcd):=by
  intro PQ
  by_cases hRoots:∀v:Fin D.components,v=c∨v=d
  · let E:=emptyCompleteAllMatchingEquiv (k1:=k1) (k2:=k2) D c d hcd hRoots hc
    exact ⟨Sum.inr (E.symm PQ),E.apply_symm_apply PQ⟩
  · let he:=actual_exterior_of_not_two_roots D c d hcd hc hRoots
    let E:=completeJointMatchingEquiv (k1:=k1) (k2:=k2) D c d hcd he hc hCover
    exact ⟨Sum.inl (E PQ),E.symm_apply_apply PQ⟩

/-- Exact ALL-genus complete two-root matching. There is no gLarge/q≥3
restriction, no omitted b=0 term, and no independent pair of slot patterns. -/
def allCompleteMatchingEquiv:
    AllJointCode (k1:=k1) (k2:=k2) D c d≃
      ((Fin k1≃CarrierSide D c)×(Fin k2≃CarrierSide D d)):=
  Equiv.ofBijective (allCodePhysical D c d hcd)
    ⟨allCodePhysical_injective D c d hcd hCover,allCodePhysical_surjective D c d hcd hCover hc⟩

end WP.V5.Stage1.FullJointMatching
