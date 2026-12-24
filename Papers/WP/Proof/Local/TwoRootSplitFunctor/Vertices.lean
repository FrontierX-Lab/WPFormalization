import Papers.WP.Proof.Local.TwoRootSplit.Split
import Papers.WP.Proof.External.MulticurveCutIsomorphism

/-! Ordinary vertex relabelling retains two ordered roots after splitting. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace WP.V5.Stage1.TwoRootSplitFunctor

def liftVertexEquiv {m n : ℕ} (e : Fin m≃Fin n) : Fin (m+1)≃Fin (n+1):=
  (finSuccEquiv' (Fin.last m)).trans
    ((Equiv.optionCongr e).trans (finSuccEquiv' (Fin.last n)).symm)

@[simp] theorem liftVertexEquiv_last {m n : ℕ} (e : Fin m≃Fin n) :
    liftVertexEquiv e (Fin.last m)=Fin.last n:=by
  simp [liftVertexEquiv]

@[simp] theorem liftVertexEquiv_castSucc {m n : ℕ} (e : Fin m≃Fin n) (v : Fin m) :
    liftVertexEquiv e (Fin.castSucc v)=Fin.castSucc (e v):=by
  simp [liftVertexEquiv,finSuccEquiv'_last_apply_castSucc,finSuccEquiv'_symm_some]

end WP.V5.Stage1.TwoRootSplitFunctor
