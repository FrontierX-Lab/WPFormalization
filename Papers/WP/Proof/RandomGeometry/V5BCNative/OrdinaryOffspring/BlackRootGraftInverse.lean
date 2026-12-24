import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftStopped

/-! The original complete stopped cell determines the grafted shape and
coordinate array, using the native crop and all genuine finite payloads. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot ComponentPruning ComponentPatch ComponentCuts TerminalPort
open WP.V5.Brownian.BC.Geometry

/-- The full original coordinates stored at a retained leaf. The red leaf
and the hole carry the unique empty coordinate, as in the original tree. -/
def croppedLeafCell (c : CroppedTree) (i : LeafNodeIndex (skeletonCell c).1) : FiniteTree :=
  packAngleTree ((blackPayloadAt c (nodeAddress (skeletonCell c).1
    (embedLeafNode (skeletonCell c).1 i))).getD .nil)

private theorem blackPayloadAt_redLeaf (c : CroppedTree) (i : LeafNodeIndex (skeletonCell c).1)
    (hi : redLeafAt c i) :
    blackPayloadAt c (nodeAddress (skeletonCell c).1 (embedLeafNode (skeletonCell c).1 i)) = none := by
  induction c with
  | redLeaf => rfl
  | blackLeaf t => exact False.elim hi
  | cubic ab l r hl hr =>
    cases i with
    | inl j => exact hl j hi
    | inr j => exact hr j hi

/-- At the actual retained red leaf the crop stores the original empty
tree, with its zero-dimensional angular coordinate. -/
theorem croppedLeafCell_red_shape (c : CroppedTree) (i : LeafNodeIndex (skeletonCell c).1)
    (hi : firstRed c = some i) : (croppedLeafCell c i).1 = .nil := by
  unfold croppedLeafCell
  rw [blackPayloadAt_redLeaf c i (firstRed_sound c i hi)]
  rfl

/-- The complete original source coordinates are recovered by grafting at
the original retained addresses, with their genuine black payloads. -/
theorem pack_actual_tree_eq_grafted_leaf_cells (t : AngleTree) (ht : allPositive t) :
    let c := crop t
    let s := (skeletonCell c).1
    let x := (skeletonCell c).2
    let shape := fun i => (croppedLeafCell c i).1
    let data := fun i => (croppedLeafCell c i).2
    packAngleTree t = (⟨graftLeafShapes s shape,(splitGraftedLeaves s shape).symm (x,data)⟩ : FiniteTree) := by
  intro c s x shape data
  have hRed : ∀ i, firstRed c = some i → shape i = .nil :=
    croppedLeafCell_red_shape c
  have hDecode := restore_fillPatchLeaves_eq_decode s x (firstRed c) shape data hRed
  have hWhole := restore_fillPatchLeaves_of_actual_crop t ht
  change restore (fillPatchLeaves s x (firstRed c)
    (fun i => (blackPayloadAt c (nodeAddress s (embedLeafNode s i))).getD .nil)) = t at hWhole
  have hChildren : (fun i => decode (shape i) (data i)) =
      (fun i => (blackPayloadAt c (nodeAddress s (embedLeafNode s i))).getD .nil) := by
    funext i
    exact decode_pack _
  rw [hChildren,hWhole] at hDecode
  rw [hDecode,pack_decode]

/-- The original half-type stopped context is recovered from the full
grafted coordinate family with the same first-cut address. -/
theorem original_stopped_context_eq_recovered_graft (h : ℕ)
    (ctx : WP.V5.BC.PrefixIndex (h+1)) (y : Coordinates (ctx.val.plug .nil))
    (hy : y ∈ halfStoppedPrefixCell h ctx)
    (ht : allPositive (decode (ctx.val.plug .nil) y)) :
    let c := crop (decode (ctx.val.plug .nil) y)
    let s := (skeletonCell c).1
    ∀ i : LeafNodeIndex s, nodeAddress s (embedLeafNode s i) = prefixContextAddress ctx.val →
      graftLeafPrefix s (fun j => (croppedLeafCell c j).1) i = ctx.val := by
  intro c s i hAddr
  have hc := halfStoppedPrefixCell_crop_eq_frame h ctx y hy
  have ha := parentFrame_prefixCellReadout_address h ctx y
  let b := FirstRecordExact.parentFrame h (prefixCellReadout h ctx y)
  have hPayload : blackPayloadAt c (nodeAddress s (embedLeafNode s i)) = some .nil := by
    rw [hAddr,← ha]
    change blackPayloadAt (crop (decode (ctx.val.plug .nil) y)) b.address = some .nil
    rw [hc]
    exact blackPayloadAt_fill b .nil
  apply graftLeafPrefix_eq_of_complete_shape
  · unfold croppedLeafCell
    rw [hPayload]
    rfl
  · have hPack := pack_actual_tree_eq_grafted_leaf_cells (decode (ctx.val.plug .nil) y) ht
    rw [pack_decode] at hPack
    exact (congrArg Sigma.fst hPack).symm
  · exact hAddr

private theorem exists_blackLeafAt_payload (c : CroppedTree) (path : List Bool)
    (t : AngleTree) (h : blackPayloadAt c path = some t) :
    ∃ i : LeafNodeIndex (skeletonCell c).1,
      nodeAddress (skeletonCell c).1 (embedLeafNode (skeletonCell c).1 i) = path ∧
      ¬ redLeafAt c i := by
  induction c generalizing path with
  | redLeaf => cases h
  | blackLeaf u =>
    cases path with
    | nil => exact ⟨(),rfl,id⟩
    | cons b tail => cases h
  | cubic ab l r hl hr =>
    cases path with
    | nil => cases h
    | cons b tail =>
      cases b
      · obtain ⟨i,hi,hColor⟩ := hl tail h
        exact ⟨Sum.inl i,congrArg (false :: ·) hi,hColor⟩
      · obtain ⟨i,hi,hColor⟩ := hr tail h
        exact ⟨Sum.inr i,congrArg (true :: ·) hi,hColor⟩

/-- The source restricted angle measure is supported on the genuine
graft coordinates, with the exact original stopped context at its
selected address. -/
theorem ae_original_stopped_context_eq_recovered_graft (h : ℕ)
    (ctx : WP.V5.BC.PrefixIndex (h+1)) :
    ∀ᵐ y ∂(WP.V5.BC.angleVolume (ctx.val.plug .nil)).restrict (halfStoppedPrefixCell h ctx),
      let c := crop (decode (ctx.val.plug .nil) y)
      let s := (skeletonCell c).1
      ∃ i : LeafNodeIndex s, firstRed c ≠ some i ∧
        nodeAddress s (embedLeafNode s i) = prefixContextAddress ctx.val ∧
        (croppedLeafCell c i).1 = .nil ∧
        graftLeafPrefix s (fun j => (croppedLeafCell c j).1) i = ctx.val := by
  filter_upwards [ae_restrict_mem (measurableSet_halfStoppedPrefixCell h ctx),
    ae_halfStoppedPrefixCell_strict h ctx] with y hy ht
  let c := crop (decode (ctx.val.plug .nil) y)
  let s := (skeletonCell c).1
  have hCrop := halfStoppedPrefixCell_crop_eq_frame h ctx y hy
  have hAddr := parentFrame_prefixCellReadout_address h ctx y
  have hPayload : blackPayloadAt c (prefixContextAddress ctx.val) = some .nil := by
    change blackPayloadAt (crop (decode (ctx.val.plug .nil) y)) (prefixContextAddress ctx.val) = _
    rw [hCrop,← hAddr]
    exact blackPayloadAt_fill _ .nil
  obtain ⟨i,hi,hBlack⟩ := exists_blackLeafAt_payload c _ _ hPayload
  refine ⟨i,fun he => hBlack (firstRed_sound c i he),hi,?_,?_⟩
  · unfold croppedLeafCell
    rw [hi,hPayload]
    rfl
  · exact original_stopped_context_eq_recovered_graft h ctx y hy
      (strict_decode_allPositive _ _ _ ht) i hi

end WP.V5.Brownian.BC.OrdinaryOffspring
