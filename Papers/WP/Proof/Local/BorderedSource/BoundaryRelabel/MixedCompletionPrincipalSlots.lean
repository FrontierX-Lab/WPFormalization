import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedCompletionPrincipalEnds

/-! Exact numbered labels of the principal mixed component in the actual
cofinite completion cut. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set Function WP.External
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

variable {a k r : ℕ} (D : MulticurveCutData (a+k) r)
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (κ : Fin (r+k) → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
    (Ico 0 (Classes.length Δ (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin (a+(k+k)) ≃ ParabolicCuspClass Δ)
local notation "C" => mixedChamberCofiniteCompletion D
local notation "M" => cutData Δ κ hi hs hd hf β
local notation "I" => mixedCompletionKeepWaists r k
local notation "P" => cutData Δ (κ ∘ I) (hi.comp (I).injective) (fun i => hs (I i))
  (fun i j h => hd (I i) (I j) ((I).injective.ne h)) hf β
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β I
local notation "old" => Fin.castAdd k


/-- The original zero-length labels give all principal cusps exactly. -/
def principalMixedCompletionCuspEquiv
    (hD : D.ConnectedWithin Finset.univ) (E : (C).Isomorphism M) (root : Fin D.components) :
    Fin a ≃ {i : Fin (a+(k+k)) // (P).cuspVertex i = parent (E.vertexEquiv (old root))} :=
  (Equiv.ofInjective (Fin.castAdd (k+k) : Fin a → _) (fun _ _ h => Fin.castAdd_inj.mp h)).trans
    (Equiv.subtypeEquivProp (funext fun i =>
      propext (native_mixed_completion_principal_cusp_labels D Δ κ hi hs hd hf β hD E root i).symm))

/-- The original positive labels give all principal formal boundary
sides exactly, allowing the literal sign of each native cut axis. -/
def principalMixedCompletionWaistEquiv
    (hD : D.ConnectedWithin Finset.univ) (E : (C).Isomorphism M) (root : Fin D.components) :
    Fin k ≃ {i : Fin k × Fin 2 // (P).edgeVertex i = parent (E.vertexEquiv (old root))} where
  toFun i := ⟨(i,if E.flip (I i) then (0 : Fin 2).rev else 0),
    (native_mixed_completion_principal_waist_side D Δ κ hi hs hd hf β hD E root i 0).mpr rfl⟩
  invFun i := i.val.1
  left_inv i := rfl
  right_inv := by
    rintro ⟨⟨i,s⟩,hs'⟩
    let rev (t : Fin 2) := if E.flip (I i) then t.rev else t
    have hInv (t : Fin 2) : rev (rev t) = t := by
      by_cases h : E.flip (I i)
      · simp [rev,h]
      · simp [rev,h]
    have h := native_mixed_completion_principal_waist_side D Δ κ hi hs hd hf β hD E root i (rev s)
    change (P).edgeVertex (i,rev (rev s)) = parent (E.vertexEquiv (old root)) ↔ rev s = 0 at h
    rw [hInv] at h
    have hs0 := congrArg rev (h.mp hs')
    rw [hInv] at hs0
    apply Subtype.ext
    exact Prod.ext rfl hs0.symm

theorem principal_mixed_completion_boundaryCount
    (hD : D.ConnectedWithin Finset.univ) (E : (C).Isomorphism M) (root : Fin D.components) :
    (P).boundaryCount (parent (E.vertexEquiv (old root))) = a + k := by
  unfold MulticurveCutData.boundaryCount MulticurveCutData.Boundary
  rw [Fintype.card_sum,
    ← Fintype.card_congr (principalMixedCompletionCuspEquiv D Δ κ hi hs hd hf β hD E root),
    ← Fintype.card_congr (principalMixedCompletionWaistEquiv D Δ κ hi hs hd hf β hD E root),
    Fintype.card_fin,Fintype.card_fin]

#print axioms principalMixedCompletionCuspEquiv
#print axioms principalMixedCompletionWaistEquiv
#print axioms principal_mixed_completion_boundaryCount

end WP.V5.BoundaryRelabelProposal
