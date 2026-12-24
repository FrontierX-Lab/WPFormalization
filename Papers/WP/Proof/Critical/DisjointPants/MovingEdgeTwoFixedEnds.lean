import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeBoundedRootMarker

/-! The connecting-arc witness keeps both original marked ends of
the same conditional complement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

namespace WP.V5.Critical.DisjointPants

open Set WP WP.External WP.Critical
open scoped Classical

/-- Two distinct approached original waists lie on the same actual
three-ended planar refined root. On forgetting the new cuffs, these
two labelled sides are two distinct specified ends of a degree-one
vertex, as required by the two-fixed-ends estimate in (K.11). -/
theorem moving_edge_connecting_root_two_fixed_ends
    {n m k : ℕ} (D : MulticurveCutData n m) (E : MulticurveCutData n k)
    {ι : Fin k ↪ Fin m} (R : D.Gluing ι E) (v : Fin D.components)
    (hOldGenus : 2 ≤ E.genus (R.vertexMap v))
    (hStable : Stable (D.genus v) (D.boundaryCount v))
    (hEuler : complexity (D.genus v) (D.boundaryCount v) ≤ 1)
    (j : Fin 2 ↪ Fin k) (b : Fin 2 → Fin 2)
    (hOld : ∀ s, D.edgeVertex (ι (j s),b s) = v)
    (hNew : ∀ e ∉ range ι, ∃ s : Fin 2, D.edgeVertex (e,s) = v) :
    let c := R.vertexMap v
    let Q := RefinedComponent.descriptor R c
    ∃ (a : Fin Q.components) (e : Fin 2 ↪ Fin (E.boundaryCount c)),
      RefinedComponent.fineVertex R c a = v ∧ Q.genus a = 0 ∧
      CutGraphData.degree Q a = 1 ∧ CutGraphData.cuspCount Q a = 2 ∧
      ∀ s, Q.cuspVertex (e s) = a ∧
        ∃ σ : {p : Fin k × Fin 2 // E.edgeVertex p = c},
          σ.val.1 = j s ∧ e s = (Fintype.equivFin (E.Boundary c)) (Sum.inr σ) := by
  dsimp only
  let c := R.vertexMap v
  let Q := RefinedComponent.descriptor R c
  let V := (Fintype.equivFin (RefinedComponent.Vertex R c)).symm
  let a : Fin Q.components := V.symm ⟨v,rfl⟩
  have ha : RefinedComponent.fineVertex R c a = v :=
    congrArg Subtype.val (V.apply_symm_apply ⟨v,rfl⟩)
  obtain ⟨hGen,hCount,hDegree,_⟩ := moving_edge_bounded_actual_root_marker D E R v
    hOldGenus hStable hEuler (j 0) (b 0) (hOld 0) hNew
  have hQGen : Q.genus a = 0 := by
    change D.genus (RefinedComponent.fineVertex R c a) = 0
    rwa [ha]
  have hQCount : Q.boundaryCount a = 3 := by
    have he := Fintype.card_congr (RefinedComponent.boundaryEquiv R c a)
    change Q.boundaryCount a = D.boundaryCount (RefinedComponent.fineVertex R c a) at he
    exact he.trans (ha.symm ▸ hCount)
  have hQDegree : CutGraphData.degree Q a = 1 ∨ CutGraphData.degree Q a = 2 := by
    have hd := Fintype.card_congr (RefinedComponent.forgottenHalfSideEquiv R c a)
    change CutGraphData.degree Q a =
      Fintype.card {s : Fin m × Fin 2 // s.1 ∉ range ι ∧ D.edgeVertex s = RefinedComponent.fineVertex R c a} at hd
    rw [ha] at hd
    exact hDegree.imp (hd.trans ·) (hd.trans ·)
  let side (s : Fin 2) := if R.flip (j s) then (b s).rev else b s
  have hFlip (s : Fin 2) : (if R.flip (j s) then (side s).rev else side s) = b s := by
    cases h : R.flip (j s) <;> simp [side,h]
  let old (s : Fin 2) : {p : Fin k × Fin 2 // E.edgeVertex p = c} :=
    ⟨(j s,side s),by rw [R.edge_eq,hFlip,hOld]⟩
  let ind (s : Fin 2) := (Fintype.equivFin (E.Boundary c)) (Sum.inr (old s))
  have hInd : Function.Injective ind := by
    intro p q he
    have h := Sum.inr.inj ((Fintype.equivFin (E.Boundary c)).injective he)
    exact j.injective (congrArg (fun r => r.val.1) h)
  have hMarked (s : Fin 2) : Q.cuspVertex (ind s) = a := by
    apply (RefinedComponent.descriptor_retained_half_side_is_marked_end_iff R c a (old s)).mpr
    change D.edgeVertex (ι (j s), if R.flip (j s) then (side s).rev else side s) = _
    rw [hFlip,ha]
    exact hOld s
  let f (s : Fin 2) : {i : Fin (E.boundaryCount c) // Q.cuspVertex i = a} :=
    ⟨ind s,hMarked s⟩
  have hTwo : 2 ≤ CutGraphData.cuspCount Q a := by
    have h := Fintype.card_le_of_injective f (fun _ _ h => hInd (congrArg Subtype.val h))
    simpa only [CutGraphData.cuspCount,Fintype.card_fin] using h
  have hSum := CutGraphData.boundaryCount_eq Q a
  have hOne : CutGraphData.degree Q a = 1 := by
    rcases hQDegree with h | h
    · exact h
    · rw [hQCount,h] at hSum
      omega
  have hEnds : CutGraphData.cuspCount Q a = 2 := by
    rw [hQCount,hOne] at hSum
    omega
  exact ⟨a,⟨ind,hInd⟩,ha,hQGen,hOne,hEnds,fun s => ⟨hMarked s,old s,rfl,rfl⟩⟩

end WP.V5.Critical.DisjointPants
