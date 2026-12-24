import Papers.WP.Proof.Local.TwoRootContraction.Cut

/-! Restore the original TWO root vertices. No geometric gluing or WP
model on the auxiliary one-root contraction is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace WP.V5.Stage1.TwoRootSplit
open WP.V5.Stage1.TwoRootContraction

/-- The deleted original root is last; all other original vertices retain
their exact auxiliary indices. This is a true equivalence, not a decoder field. -/
def restoreVertexEquiv {q : ℕ} (d : Fin q) : Fin q≃Fin ((q-1)+1):=
  ((Equiv.optionSubtypeNe d).symm.trans (Equiv.optionCongr (retainedEnum d))).trans
    (finSuccEquiv' (Fin.last (q-1))).symm

@[simp] theorem restoreVertex_deleted {q : ℕ} (d : Fin q) :
    restoreVertexEquiv d d=Fin.last (q-1):=by
  simp [restoreVertexEquiv]

@[simp] theorem restoreVertex_retained {q : ℕ} (d : Fin q) (v : RetainedVertex d) :
    restoreVertexEquiv d v.val=Fin.castSucc (retainedEnum d v):=by
  simp [restoreVertexEquiv,Equiv.optionSubtypeNe_symm_of_ne v.property]

/-- In particular both original root indices remain separate after the
split; the temporary contraction has not identified actual carriers. -/
theorem restoreVertex_roots_distinct {q : ℕ} (c d : Fin q) (hcd : c≠d) :
    restoreVertexEquiv d c≠restoreVertexEquiv d d:=
  fun h=>hcd ((restoreVertexEquiv d).injective h)

end WP.V5.Stage1.TwoRootSplit
