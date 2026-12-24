import Papers.WP.Proof.Local.TwoRootSplitFunctor.Vertices

/-! Transport actual halfside colours and individually labelled cusp colours
through the existing complete descriptor isomorphism. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace WP.V5.Stage1.TwoRootSplitFunctor
open WP.External WP.V5.Local.CutSlot
variable {n r : ℕ} {E F : MulticurveCutData n r}
  (I : E.Isomorphism F) {w : Fin E.components} {v : Fin F.components}
  (hroot : I.vertexEquiv w=v)

/-- Reuse the original physical edge/germ map; no new edge naming is chosen. -/
def rootSideEquiv : CarrierSide E w≃CarrierSide F v:=
  I.halfEdgeEquiv.subtypeEquiv (by
    intro q
    rw [I.halfEdgeEquiv_incidence,←hroot]
    exact I.vertexEquiv.injective.eq_iff.symm)

@[simp] theorem rootSideEquiv_val (q : CarrierSide E w) :
    (rootSideEquiv I hroot q).val=I.halfEdgeEquiv q.val:=rfl

/-- The cusp INDEX is unchanged, not only the cardinality of its root fibre. -/
def rootCuspEquiv : {i : Fin n // E.cuspVertex i=w}≃{i : Fin n // F.cuspVertex i=v}:=
  (Equiv.refl (Fin n)).subtypeEquiv (by
    intro i
    change E.cuspVertex i=w↔F.cuspVertex i=v
    rw [←I.cusp_eq i,←hroot]
    exact I.vertexEquiv.injective.eq_iff.symm)

@[simp] theorem rootCuspEquiv_val (i : {i : Fin n // E.cuspVertex i=w}) :
    (rootCuspEquiv I hroot i).val=i.val:=rfl

end WP.V5.Stage1.TwoRootSplitFunctor
