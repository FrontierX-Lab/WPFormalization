import Papers.WP.Proof.Local.TwoRootJointMatching.Roundtrip
import Papers.WP.Proof.Local.SlotMatching.Equivalence

/-! Actual complete normal matching data. These lemmas do not infer an
inverse from cardinality or add a desired correspondence assumption. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.JointMatchingExact
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.CutEdgeReindex
open WP.V5.SlotMatching WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.TwoRootSplit
open WP.V5.Stage1.TwoRootContraction WP.V5.Stage1.JointMatching
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)
 (p:SlotPattern (k1+k2))(M:NormalMatching (k1:=k1) (k2:=k2) D c d p)

include M in
theorem normal_roots_ne:c≠d := by
  intro h
  have he:(Fin.castSucc (root p):Fin (Fintype.card (Vertex p)+1))=
      Fin.last (Fintype.card (Vertex p)):=
    M.2.2.2.2.property.1.symm.trans ((congrArg M.2.2.2.2.val.vertexEquiv h).trans
      M.2.2.2.2.property.2.1)
  exact (ne_of_lt (Fin.castSucc_lt_last (root p))) he

end WP.V5.Stage1.JointMatchingExact
