import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyReading
import Papers.WP.Proof.Local.TwoRootExactMatching.CompleteInverse

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
open WP.V5.Stage1.TwoRootContraction WP.V5.Stage1.JointMatching
open WP.V5.Stage1.JointMatchingExact WP.V5.SlotMatching
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)(hcd:c≠d)
include hcd

/-- A genuine nonempty-exterior complete matching cannot be a two-vertex
empty-exterior cut. This follows from its whole actual descriptor. -/
theorem exterior_matching_not_two_roots (p:SlotPattern (k1+k2))
    (M:NormalMatching D c d p):¬(∀v:Fin D.components,v=c∨v=d):=by
  intro hRoots
  let A:=contractedCut D c d hcd
  let z:=contractedRoot D c d hcd
  let N:=normalContractMatching D c d hcd p M
  obtain ⟨i,hi⟩:=labOfMatching_exterior A z p N
  apply hi
  exact (contractVertex_eq_root_iff D c d hcd _).mpr (hRoots _)

/-- Connectedness supplies an actual auxiliary exterior vertex whenever
the two ordered roots do not exhaust the original cut. -/
theorem actual_exterior_of_not_two_roots (hc:D.ConnectedWithin Finset.univ)
    (hn:¬(∀v:Fin D.components,v=c∨v=d)):
    WP.V5.SlotQuotient.HasExterior (contractedCut D c d hcd) (contractedRoot D c d hcd):=by
  obtain ⟨v,hv⟩:=not_forall.mp hn
  exact contracted_hasExterior_of_outside D c d hcd hc v
    (fun h=>hv (Or.inl h)) (fun h=>hv (Or.inr h))

end WP.V5.Stage1.FullJointMatching
