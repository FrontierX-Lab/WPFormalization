import Papers.WP.Proof.External.MulticurveCutData

/-! A pure finite vertex contraction, used ONLY as an auxiliary slot
partition. It does not identify two actual geometric surfaces or roots. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace WP.V5.Stage1.TwoRootContraction

abbrev RetainedVertex {q : ℕ} (d : Fin q) := {v : Fin q // v≠d}

def retainedEnum {q : ℕ} (d : Fin q) : RetainedVertex d≃Fin (q-1):=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl (fun v : Fin q=>v=d),Fintype.card_subtype_eq,Fintype.card_fin])

/-- Collapse the second root onto the first while retaining every other
original vertex, including its individual identity. -/
def collapse {q : ℕ} (c d : Fin q) (hcd : c≠d) (v : Fin q) : RetainedVertex d:=
  if hv : v=d then ⟨c,hcd⟩ else ⟨v,hv⟩

@[simp] theorem collapse_left {q : ℕ} (c d : Fin q) (hcd : c≠d) :
    collapse c d hcd c=⟨c,hcd⟩:=by simp [collapse,hcd]

@[simp] theorem collapse_right {q : ℕ} (c d : Fin q) (hcd : c≠d) :
    collapse c d hcd d=⟨c,hcd⟩:=by simp [collapse]

@[simp] theorem collapse_retained {q : ℕ} (c d : Fin q) (hcd : c≠d) (v : RetainedVertex d) :
    collapse c d hcd v.val=v:=by simp [collapse,v.property]

/-- The contracted root has EXACTLY the two original root vertices as its
preimage. No third vertex, edge endpoint or cusp label is merged. -/
theorem collapse_eq_root_iff {q : ℕ} (c d : Fin q) (hcd : c≠d) (v : Fin q) :
    collapse c d hcd v=⟨c,hcd⟩ ↔ v=c ∨ v=d:=by
  by_cases hv : v=d
  · subst v
    simp
  · simp [collapse,hv,Subtype.ext_iff]

/-- Away from the two roots, original individual vertices are recovered. -/
theorem collapse_eq_other_iff {q : ℕ} (c d : Fin q) (hcd : c≠d)
    (w : RetainedVertex d) (hw : w.val≠c) (v : Fin q) :
    collapse c d hcd v=w ↔ v=w.val:=by
  by_cases hv : v=d
  · subst v
    have hdw : d≠w.val:=Ne.symm w.property
    simp [collapse,Subtype.ext_iff,Ne.symm hw,hdw]
  · simp [collapse,hv,Subtype.ext_iff]

end WP.V5.Stage1.TwoRootContraction
