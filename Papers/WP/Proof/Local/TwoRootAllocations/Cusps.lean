import Papers.WP.Proof.Local.TwoRootAllocations.Coordinates

/-! ALL individually labelled cusp allocations, not just their total count.
The normal unused-colour convention removes every spurious multiplicity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace WP.V5.Stage1.PairAllocation

/-- Exactly the normal cusp arrays of a genuine joint matching. -/
def CuspData {q n : ℕ} (w : Fin q) :=
  Σsigma : Fin n→Fin q,{col : Fin n→Fin 2 // ∀i,sigma i≠w→col i=1}

def cuspCoordinates {q n : ℕ} (w : Fin q) : CuspData (n:=n) w≃(Fin n → CoordinateData w) where
  toFun z i:=⟨z.1 i,⟨z.2.val i,z.2.property i⟩⟩
  invFun f:=⟨fun i=>(f i).1,⟨fun i=>(f i).2.val,fun i=>(f i).2.property⟩⟩
  left_inv:=by rintro ⟨sigma,⟨col,hcol⟩⟩;rfl
  right_inv:=by
    intro f
    funext i
    apply Sigma.ext rfl
    apply heq_of_eq
    exact Subtype.ext rfl

/-- Complete BOTH-direction reindexing to every target cusp map. -/
def cuspSplitEquiv {q n : ℕ} (w : Fin q) : CuspData (n:=n) w≃(Fin n→Fin (q+1)):=
  (cuspCoordinates w).trans (Equiv.piCongrRight (fun _ : Fin n=>coordinateSplit w))

@[simp] theorem cuspSplitEquiv_apply {q n : ℕ} (w : Fin q)
    (sigma : Fin n→Fin q) (col : Fin n→Fin 2) (hcol : ∀i,sigma i≠w→col i=1) (i : Fin n) :
    cuspSplitEquiv w ⟨sigma,⟨col,hcol⟩⟩ i=
      if sigma i=w then if col i=0 then Fin.castSucc w else Fin.last q else Fin.castSucc (sigma i):=rfl

/-- No label is forgotten and no unwanted 2^n factor is introduced. -/
theorem cusp_assignment_card {q n : ℕ} (w : Fin q) : Nat.card (CuspData (n:=n) w)=(q+1)^n:=by
  rw [Nat.card_congr (cuspSplitEquiv w)]
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]

end WP.V5.Stage1.PairAllocation
