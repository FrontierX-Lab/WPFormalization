import Papers.WP.Proof.Local.TwoRootSourceWeights.Vectors

/-! Each original cusp LABEL belongs to its original one of the two roots,
with cardinalities proved by the same complete isomorphism. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.PairSourceWeight
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.Stage1.JointMatching WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.TwoRootSplitFunctor
variable {n r k1 k2 : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components)
  (p : SlotPattern (k1+k2)) (M : NormalMatching D c d p)

include M in
theorem matching_roots_distinct : c≠d:=by
  intro h
  apply Fin.castSucc_ne_last (root p)
  exact M.2.2.2.2.property.1.symm.trans
    ((congrArg M.2.2.2.2.val.vertexEquiv h).trans M.2.2.2.2.property.2.1)

theorem first_cusp_label (i : Fin n) :
    D.cuspVertex i=c ↔ (nominalTwoCut p M.1 M.2.1 M.2.2.1 (D.genus c) (D.genus d) M.2.2.2.1).cuspVertex i=Fin.castSucc (root p):=by
  constructor
  · intro hi
    exact (M.2.2.2.2.val.cusp_eq i).symm.trans
      ((congrArg M.2.2.2.2.val.vertexEquiv hi).trans M.2.2.2.2.property.1)
  · intro hi
    exact M.2.2.2.2.val.vertexEquiv.injective
      ((M.2.2.2.2.val.cusp_eq i).trans (hi.trans M.2.2.2.2.property.1.symm))

theorem second_cusp_label (i : Fin n) :
    D.cuspVertex i=d ↔ (nominalTwoCut p M.1 M.2.1 M.2.2.1 (D.genus c) (D.genus d) M.2.2.2.1).cuspVertex i=Fin.last (Fintype.card (Vertex p)):=by
  constructor
  · intro hi
    exact (M.2.2.2.2.val.cusp_eq i).symm.trans
      ((congrArg M.2.2.2.2.val.vertexEquiv hi).trans M.2.2.2.2.property.2.1)
  · intro hi
    exact M.2.2.2.2.val.vertexEquiv.injective
      ((M.2.2.2.2.val.cusp_eq i).trans (hi.trans M.2.2.2.2.property.2.1.symm))

/-- The two independent source cusp counts, not only their sum. -/
theorem first_cusp_card :
    Fintype.card {i : Fin n // D.cuspVertex i=c}=
      Fintype.card {i : Fin n // (nominalTwoCut p M.1 M.2.1 M.2.2.1 (D.genus c) (D.genus d) M.2.2.2.1).cuspVertex i=Fin.castSucc (root p)}:=
  Fintype.card_congr (rootCuspEquiv M.2.2.2.2.val M.2.2.2.2.property.1)

theorem second_cusp_card :
    Fintype.card {i : Fin n // D.cuspVertex i=d}=
      Fintype.card {i : Fin n // (nominalTwoCut p M.1 M.2.1 M.2.2.1 (D.genus c) (D.genus d) M.2.2.2.1).cuspVertex i=Fin.last (Fintype.card (Vertex p))}:=
  Fintype.card_congr (rootCuspEquiv M.2.2.2.2.val M.2.2.2.2.property.2.1)

end WP.V5.Stage1.PairSourceWeight
