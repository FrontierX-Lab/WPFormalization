import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedCarrier

/-! The exact root of the full finite forest is obtained by the original
swing across the two incoming half edges. The red-root case uses
the original red folded leaf as the first half. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot OrdinaryOffspring CyclicReroot FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry

def forestDownTrees (d : FiniteForestSeed) (i : LeafNodeIndex d.1.shape) : FiniteTree :=
  forestSlotTree d (.inr i)

def forestDownTree (d : FiniteForestSeed) : FiniteTree :=
  graftFiniteTree d.1.shape d.2.1.1 (fun i => (forestDownTrees d i).1)
    (fun i => (forestDownTrees d i).2)

def forestUpTree (d : FiniteForestSeed) : FiniteTree := forestSlotTree d (.inl ())

def fullForestTree (d : FiniteForestSeed) : FiniteTree :=
  swingFiniteTree (forestUpTree d) (forestDownTree d)

private theorem patch_black_leaf_type_half (p : PatchShape) (x : Coordinates p.shape)
    (h : BlobPatchCell p x) (i : LeafNodeIndex p.shape) (hi : p.redLeaf ≠ some (.inr i)) :
    graftLeafIncoming (patchIncomingType p) p.shape x i ≤ Real.pi / 2 := by
  obtain ⟨s,l⟩ := p
  cases l with
  | none =>
    exact ordinary_black_patch_graftLeafIncoming_le_half _ s x none h i (by simp)
  | some l =>
    cases l with
    | inl u =>
      cases u
      have he : patchIncomingType ⟨s,some (.inl ())⟩ = 0 := by
        simp [patchIncomingType,RootPortRed]
      change graftLeafIncoming (patchIncomingType ⟨s,some (.inl ())⟩) s x i ≤ _
      rw [he]
      exact redIncoming_graftLeafIncoming_le_half s x h i
    | inr z =>
      exact ordinary_black_patch_graftLeafIncoming_le_half _ s x (some z) h i
        (fun hj => hi (congrArg (Option.map Sum.inr) hj))

theorem forestDownTree_strict (d : FiniteForestSeed) (h : BlobPatchCell d.1 d.2.1.1)
    (hChild : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2) :
    StrictAdmissible (patchIncomingType d.1) (forestDownTree d).1 (forestDownTree d).2 := by
  apply strictAdmissible_graft _ _ _ _ _ h.1
  intro i
  let θ := graftLeafIncoming (patchIncomingType d.1) d.1.shape d.2.1.1 i
  have hθ := graftLeafIncoming_bounds_of_strict _ _ _ h.1 i
  change StrictAdmissible θ (forestSlotTree d (.inr i)).1 (forestSlotTree d (.inr i)).2
  by_cases hi : d.1.redLeaf = some (.inr i)
  · rw [forestSlotTree_red d (.inr i) hi]
    exact hθ
  · rw [forestSlotTree_black d (.inr i) hi]
    exact strict_of_incoming_le _ _ hθ.1 (patch_black_leaf_type_half d.1 _ h i hi)
      (hChild ⟨.inr i,hi⟩)

theorem fullForestTree_strict (d : FiniteForestSeed) (h : BlobPatchCell d.1 d.2.1.1)
    (hChild : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2) :
    StrictAdmissible 0 (fullForestTree d).1 (fullForestTree d).2 := by
  classical
  let B := forestUpTree d
  let A := forestDownTree d
  have hDown := forestDownTree_strict d h hChild
  change StrictAdmissible 0 (swingLeft B.1 A.1) (swingCoordinates B.1 A.1 (B.2,A.2))
  apply (swingCoordinates_free_iff B.1 A.1 B.2 A.2).mpr
  obtain ⟨hUpFree,hUpOpp⟩ : StrictAdmissible 0 B.1 B.2 ∧ rootOpposite B.1 B.2 ≤ patchIncomingType d.1 := by
    by_cases hRoot : RootPortRed d.1
    · have hB : B = finiteEmptyTree := forestSlotTree_red d (.inl ()) hRoot
      rw [hB,patchIncomingType,ite_eq_left hRoot]
      exact ⟨⟨le_rfl,Real.pi_pos⟩,le_rfl⟩
    · have hB : B = d.2.2 ⟨.inl (),hRoot⟩ := forestSlotTree_black d (.inl ()) hRoot
      have hUp : StrictAdmissible (Real.pi / 2) B.1 B.2 := by
        rw [hB]
        exact hChild ⟨.inl (),hRoot⟩
      rw [patchIncomingType,ite_eq_right hRoot]
      exact ⟨strict_free _ _ _ hUp,by linarith [strict_root_sum _ _ _ hUp]⟩
  exact ⟨hUpFree,strict_free _ _ _ hDown,by linarith [strict_root_sum _ _ _ hDown]⟩

private def splitForestRootTag (d : FiniteForestSeed) :
    (NodeIndex (forestUpTree d).1 ⊕
      (CubicIndex d.1.shape ⊕ (Σ i : LeafNodeIndex d.1.shape, NodeIndex (forestDownTrees d i).1))) ≃
      ForestGraftTag d where
  toFun
    | .inl v => .inr ⟨.inl (),v⟩
    | .inr (.inl c) => .inl c
    | .inr (.inr ⟨i,v⟩) => .inr ⟨.inr i,v⟩
  invFun
    | .inl c => .inr (.inl c)
    | .inr ⟨.inl (),v⟩ => .inl v
    | .inr ⟨.inr i,v⟩ => .inr (.inr ⟨i,v⟩)
  left_inv := by rintro (v | (c | ⟨i,v⟩)) <;> rfl
  right_inv := by
    rintro (c | ⟨i,v⟩)
    · rfl
    · rcases i with ⟨⟩ | i <;> rfl

def forestRootTagEquiv (d : FiniteForestSeed) :
    NodeIndex (forestUpTree d).1 ⊕ NodeIndex (forestDownTree d).1 ≃ ForestGraftTag d :=
  (Equiv.sumCongr (Equiv.refl _)
    (graftNodeIndexEquiv d.1.shape (fun i => (forestDownTrees d i).1))).trans (splitForestRootTag d)

theorem forestRootTagEquiv_down (d : FiniteForestSeed)
    (q : CubicIndex d.1.shape ⊕ (Σ i : LeafNodeIndex d.1.shape, NodeIndex (forestDownTrees d i).1)) :
    forestRootTagEquiv d
      (.inr ((graftNodeIndexEquiv d.1.shape (fun i => (forestDownTrees d i).1)).symm q)) =
        splitForestRootTag d (.inr q) := by
  let E := graftNodeIndexEquiv d.1.shape (fun i => (forestDownTrees d i).1)
  change splitForestRootTag d (.inr (E (E.symm q))) = _
  rw [E.apply_symm_apply]

theorem forestRootTagEquiv_cubic (d : FiniteForestSeed) (c : CubicIndex d.1.shape) :
    forestRootTagEquiv d
      (.inr ((graftNodeIndexEquiv d.1.shape (fun i => (forestDownTrees d i).1)).symm (.inl c))) =
        .inl c := by
  rw [forestRootTagEquiv_down]
  rfl

theorem forestRootTagEquiv_child (d : FiniteForestSeed) (i : LeafNodeIndex d.1.shape)
    (v : NodeIndex (forestDownTrees d i).1) :
    forestRootTagEquiv d
      (.inr ((graftNodeIndexEquiv d.1.shape (fun i => (forestDownTrees d i).1)).symm (.inr ⟨i,v⟩))) =
        .inr ⟨.inr i,v⟩ := by
  rw [forestRootTagEquiv_down]
  rfl

def fullForestVertexEquiv (d : FiniteForestSeed) :
    Vertex (.inl (fullForestTree d)) ≃ GraftVertex (finiteGraftedData d) :=
  (vertexIndexEquiv (fullForestTree d)).symm.trans
    ((swingNodeEquiv (forestUpTree d).1 (forestDownTree d).1).symm.trans
      ((forestRootTagEquiv d).trans (forestGraftTagEquiv d)))

end WP.V5.Brownian.BC.FiniteForestCoding
