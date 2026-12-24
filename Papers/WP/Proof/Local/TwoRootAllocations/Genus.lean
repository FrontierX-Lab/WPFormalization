import Papers.WP.Proof.Local.TwoRootAllocations.Coordinates

/-! Auxiliary genus normalization is equivalent to two SEPARATE prescribed
root genera, retaining every individual exterior genus and no ambient shift. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace WP.V5.Stage1.PairAllocation

def genusSplitEquiv {q : ℕ} (w : Fin q) (h0 h1 : ℕ) :
    {gen : Fin q→ℕ // gen w=h0+h1}≃
      {h : Fin (q+1)→ℕ // h (Fin.castSucc w)=h0 ∧ h (Fin.last q)=h1} where
  toFun gen:=⟨Fin.lastCases h1 (fun v=>if v=w then h0 else gen.val v),by simp⟩
  invFun h:=⟨fun v=>if v=w then h0+h1 else h.val (Fin.castSucc v),by simp⟩
  left_inv:=by
    intro gen
    apply Subtype.ext
    funext v
    by_cases hv : v=w
    · subst v;simp [gen.property]
    · simp [hv]
  right_inv:=by
    intro h
    apply Subtype.ext
    funext v
    refine Fin.lastCases ?_ (fun a=>?_) v
    · simp [h.property.2]
    · by_cases ha : a=w
      · subst a;simp [h.property.1]
      · simp [ha]

end WP.V5.Stage1.PairAllocation
