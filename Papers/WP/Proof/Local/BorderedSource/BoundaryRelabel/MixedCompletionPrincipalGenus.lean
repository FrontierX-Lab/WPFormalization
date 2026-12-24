import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedCompletionNativeCoarsening

/-! Cutting away the auxiliary pants recovers the actual genus dictated
by the original connected sewing graph. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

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


/-- The actual retained core has the original genus, counting each
moved or loop original seam once and no auxiliary seam. -/
theorem native_mixed_completion_principal_genus (hD : D.ConnectedWithin Finset.univ) (E : (C).Isomorphism M) (root : Fin D.components)
    {g : ℕ}
    (hg : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components) :
    (P).genus (parent (E.vertexEquiv (old root))) = g := by
  classical
  let principal := parent (E.vertexEquiv (old root))
  let V : Fin D.components ↪ Fin (M).components :=
    ⟨E.vertexEquiv ∘ old, E.vertexEquiv.injective.comp (fun _ _ h => Fin.castAdd_inj.mp h)⟩
  let A := (Finset.univ : Finset (Fin (M).components)).filter (fun v => parent v = principal)
  let B := (Finset.univ : Finset (Fin (r+k))).filter (fun i =>
    i ∉ range I ∧ parent ((M).edgeVertex (i,0)) = principal)
  have hA : A = Finset.univ.map V := by
    ext v
    obtain ⟨w,rfl⟩ := E.vertexEquiv.surjective v
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Finset.mem_univ,true_and]
    rw [eq_comm]
    have h := (native_mixed_completion_coarse_chambers D Δ κ hi hs hd hf β hD E).1 root w
    refine h.trans ?_
    change (∃ c, old c = w) ↔ ∃ c, E.vertexEquiv (old c) = E.vertexEquiv w
    constructor
    · rintro ⟨c,he⟩
      exact ⟨c,congrArg E.vertexEquiv he⟩
    · rintro ⟨c,he⟩
      exact ⟨c,E.vertexEquiv.injective he⟩
  let U : Fin r ↪ Fin (r+k) := ⟨old, fun _ _ h => Fin.castAdd_inj.mp h⟩
  have hB : B = Finset.univ.map U := by
    ext i
    simp only [B,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Finset.mem_univ,true_and]
    refine Fin.addCases ?_ ?_ i
    · intro e
      refine ⟨fun _ => ⟨e,rfl⟩,fun _ => ⟨?_,?_⟩⟩
      · rintro ⟨u,hu⟩
        change Fin.natAdd r u = old e at hu
        have hv := congrArg Fin.val hu
        simp only [Fin.val_natAdd,Fin.val_castAdd] at hv
        omega
      · let j : Fin 2 := if E.flip (old e) then 1 else 0
        have hj : (if E.flip (old e) then j.rev else j) = 0 := by
          by_cases he : E.flip (old e)
          · simp [j,he]
          · simp [j,he]
        have hFine := E.edge_eq (old e) j
        rw [hj,completion_edge_original] at hFine
        rw [← hFine,eq_comm]
        exact ((native_mixed_completion_coarse_chambers D Δ κ hi hs hd hf β hD E).1
          root (old (D.edgeVertex (e,j)))).mpr ⟨_,rfl⟩
    · intro e
      constructor
      · rintro ⟨h, _⟩
        exact (h ⟨e,rfl⟩).elim
      · rintro ⟨u,hu⟩
        change old u = Fin.natAdd r e at hu
        have hv := congrArg Fin.val hu
        simp only [Fin.val_natAdd,Fin.val_castAdd] at hv
        omega
  have hSum : (∑ v ∈ A, (M).genus v) = ∑ v : Fin D.components, D.genus v := by
    rw [hA,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro c _
    change (M).genus (E.vertexEquiv (old c)) = D.genus c
    rw [E.genus_eq]
    simp only [mixedChamberCofiniteCompletion,Fin.addCases_left]
  have hCardA : A.card = D.components := by rw [hA,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  have hCardB : B.card = r := by rw [hB,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  have he := native_ordered_coarse_chamber_genus Δ κ hi hs hd hf β I principal
  change (∑ v ∈ A, (M).genus v) + B.card + 1 = A.card + (P).genus principal at he
  rw [hSum,hCardA,hCardB] at he
  change (P).genus principal = g
  omega

#print axioms native_mixed_completion_principal_genus

end WP.V5.BoundaryRelabelProposal
