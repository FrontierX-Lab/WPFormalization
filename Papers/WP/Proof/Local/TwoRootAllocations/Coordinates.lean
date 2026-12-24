import Papers.WP.Proof.Local.TwoRootSplit.Split

/-! Splitting one normal finite vertex coordinate. The unused colour is
fixed exactly as in the genuine normal joint matching; no extra multiplicity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.PairAllocation

/-- Ordinary finite label bookkeeping, not geometry or a result field. -/
def CoordinateData {q : ℕ} (w : Fin q) := Σv : Fin q,{b : Fin 2 // v≠w→b=1}

/-- The two source root colours become two SEPARATE target root vertices. -/
def coordinateSplit {q : ℕ} (w : Fin q) : CoordinateData w≃Fin (q+1) where
  toFun z:=if z.1=w then if z.2.val=0 then Fin.castSucc w else Fin.last q else Fin.castSucc z.1
  invFun:=Fin.lastCases (motive:=fun _ : Fin (q+1)=>CoordinateData w) ⟨w,⟨1,fun h=>False.elim (h rfl)⟩⟩
    (fun v=>⟨v,⟨if v=w then 0 else 1,by intro hv;simp [hv]⟩⟩)
  left_inv:=by
    rintro ⟨v,⟨b,hb⟩⟩
    by_cases hv : v=w
    · subst v
      fin_cases b <;> simp
    · have hb1 : b=1:=hb hv
      subst b
      simp [hv]
  right_inv:=by
    intro a
    refine Fin.lastCases ?_ (fun v=>?_) a
    · rw [Fin.lastCases_last]
      simp
    · rw [Fin.lastCases_castSucc]
      by_cases hv : v=w <;> simp [hv]

end WP.V5.Stage1.PairAllocation
