import Papers.WP.Proof.External.MulticurveCutData
import Papers.WP.Proof.Local.Targets.FNDomain

/-! A connected graph of three-ended pieces exists in every stable type. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.DisjointCarriers

open Set WP.External WP.V5.Local.Statements

private def pantsPathFlags (k : ℕ) : Fin k × Fin 2 ↪ Fin (k + 1) × Fin 3 where
  toFun e := (if e.2 = 0 then e.1.castSucc else e.1.succ, Fin.castLE (by decide) e.2)
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have hab : a = b := Fin.ext (congrArg (fun z : Fin (k + 1) × Fin 3 => z.2.val) h)
    subst b
    have h₁ := congrArg (fun z : Fin (k + 1) × Fin 3 => z.1.val) h
    change (if a = 0 then i.castSucc else i.succ).val =
      (if a = 0 then j.castSucc else j.succ).val at h₁
    have hij : i.val = j.val := by
      by_cases ha : a = 0 <;> simpa [ha] using h₁
    exact Prod.ext (Fin.ext hij) rfl

private def pantsFlagPlacement (k g n : ℕ) (h : k + 3 = 2 * g + n) :
    Fin n ⊕ (Fin (k + g) × Fin 2) ≃ Fin (k + 1) × Fin 3 := by
  classical
  let path := pantsPathFlags k
  let pathFlags : Set (Fin (k + 1) × Fin 3) := range path
  let ep : Fin k × Fin 2 ≃ pathFlags := Equiv.ofInjective path path.injective
  have hComplement := (Fintype.card_congr (Equiv.Set.sumCompl pathFlags))
  rw [Fintype.card_sum, ← Fintype.card_congr ep] at hComplement
  simp only [Fintype.card_prod,Fintype.card_fin] at hComplement
  have hRest : Fintype.card (Fin n ⊕ (Fin g × Fin 2)) = Fintype.card (↑pathFlagsᶜ : Type) := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum]
    omega
  exact (Equiv.sumCongr (Equiv.refl (Fin n))
      ((Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl (Fin 2))).trans
        (Equiv.sumProdDistrib (Fin k) (Fin g) (Fin 2)))).trans
    ((Equiv.sumAssoc (Fin n) (Fin k × Fin 2) (Fin g × Fin 2)).symm.trans
      ((Equiv.sumCongr (Equiv.sumComm (Fin n) (Fin k × Fin 2))
        (Equiv.refl (Fin g × Fin 2))).trans
        ((Equiv.sumAssoc (Fin k × Fin 2) (Fin n) (Fin g × Fin 2)).trans
          ((Equiv.sumCongr ep (Fintype.equivOfCardEq hRest)).trans
            (Equiv.Set.sumCompl pathFlags)))))

private theorem pantsFlagPlacement_path (k g n : ℕ) (h : k + 3 = 2 * g + n)
    (e : Fin k) (j : Fin 2) :
    pantsFlagPlacement k g n h (Sum.inr (Fin.castAdd g e, j)) =
      pantsPathFlags k (e, j) := by
  simp [pantsFlagPlacement, Equiv.prodCongr_apply]

/-- Every stable type has a connected trivalent placement of actual labels
for sewing genus-zero three-ended pieces. A spanning path uses `k` edges,
and the remaining `g` edges pair disjoint slots without changing any label. -/
theorem exists_prescribed_connected_pants_graph (g n : ℕ) (h : WP.Stable g n) :
    ∃ D : MulticurveCutData n (pantsDimension g n),
      D.components = 2 * g + n - 2 ∧ D.ConnectedWithin Finset.univ ∧
        (∀ c, D.genus c = 0) ∧ ∀ c, D.boundaryCount c = 3 := by
  classical
  let k := 2 * g + n - 3
  have hK : k + 3 = 2 * g + n := by
    unfold WP.Stable at h
    dsimp only [k]
    omega
  have hR : k + g = pantsDimension g n := by unfold pantsDimension; omega
  rw [← hR]
  let E := pantsFlagPlacement k g n hK
  let D : MulticurveCutData n (k+g) :=
    { components := k+1
      genus := fun _ => 0
      cuspVertex := fun c => (E (.inl c)).1
      edgeVertex := fun e => (E (.inr e)).1 }
  refine ⟨D,by change k + 1 = _; omega,?_,fun _ => rfl,?_⟩
  · have hEdge (i : Fin k) : D.AdjacentWithin Finset.univ i.castSucc i.succ := by
      refine ⟨Finset.mem_univ _,Finset.mem_univ _,Fin.castAdd g i,Or.inl ⟨?_,?_⟩⟩
      · change (E (.inr (Fin.castAdd g i,0))).1 = i.castSucc
        rw [show E (.inr (Fin.castAdd g i,0)) = _ from pantsFlagPlacement_path k g n hK i 0]
        rfl
      · change (E (.inr (Fin.castAdd g i,1))).1 = i.succ
        rw [show E (.inr (Fin.castAdd g i,1)) = _ from pantsFlagPlacement_path k g n hK i 1]
        rfl
    have hPath (i : Fin (k+1)) : Relation.ReflTransGen (D.AdjacentWithin Finset.univ) 0 i := by
      induction i using Fin.induction with
      | zero => exact Relation.ReflTransGen.refl
      | succ i ih => exact ih.tail (hEdge i)
    let _ : Std.Symm (D.AdjacentWithin Finset.univ) := ⟨by
      rintro a b ⟨ha, hb, e, he | he⟩
      · exact ⟨hb, ha, e, Or.inr he.symm⟩
      · exact ⟨hb, ha, e, Or.inl he.symm⟩⟩
    refine ⟨⟨0, Finset.mem_univ _⟩, fun a _ b _ => ?_⟩
    exact (symm (hPath a)).trans (hPath b)
  · intro c
    let U := {v : Fin (k+1) // v = c}
    let _ : Unique U := ⟨⟨c,rfl⟩,fun v => Subtype.ext v.property⟩
    let p : Fin (k + 1) × Fin 3 → Prop := fun z => z.1 = c
    let q : Fin n ⊕ (Fin (k + g) × Fin 2) → Prop := fun z => p (E z)
    let e : D.Boundary c ≃ U × Fin 3 :=
      (Equiv.subtypeSum (p := q)).symm.trans
        ((E.subtypeEquivOfSubtype (p := p)).trans
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun v : Fin (k + 1) => v = c)))
    rw [MulticurveCutData.boundaryCount,Fintype.card_congr e,Fintype.card_prod,Fintype.card_unique,
      Fintype.card_fin,one_mul]

end WP.V5.Stage1.DisjointCarriers
