import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftPatch
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftPrefix

/-! A genuine marked black angular cell with its actual finite forest
produces the matching original earliest-cut source coordinate. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot hiding halfType
open Common ComponentPruning ComponentPatch ComponentCuts ComponentOriginal
open WP.V5.Brownian.BC.Geometry TerminalPort FixedCutProduct

private theorem coordinateCast_spec (θ : ℝ) (s t : Shape) (h : s = t) (x : Coordinates t) :
    let y := cast (congrArg Coordinates h.symm) x
    decode s y = decode t x ∧ (WP.V5.BC.Admissible θ s y ↔ WP.V5.BC.Admissible θ t x) := by
  subst s
  exact ⟨rfl,Iff.rfl⟩

/-- The fixed original stopped cell is precisely obtained by the literal
graft coordinate map whenever its physical patch and complete child
domains satisfy the original cut rules. -/
theorem actual_stopped_graft_coordinates (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1))
    (s : Shape) (x : Coordinates s)
    (red : Option (LeafNodeIndex s)) (shape : LeafNodeIndex s → Shape)
    (z : ∀ j, Coordinates (shape j)) (mark : LeafNodeIndex s)
    (hMark : red ≠ some mark) (hNil : shape mark = .nil)
    (hRed : ∀ i, red = some i → shape i = .nil)
    (hCell : BlobPatchCell ⟨s,red.map Sum.inr⟩ x)
    (hSide : ∀ i, StrictAdmissible (graftLeafIncoming halfType.val s x i) (shape i) (z i))
    (hHalf : ∀ i, red ≠ some i → incomingNonobtuse (decode (shape i) (z i)))
    (hCtx : c.val = graftLeafPrefix s shape mark) :
    ∃ hShape : c.val.plug .nil = graftLeafShapes s shape,
      let y := cast (congrArg Coordinates hShape.symm) ((splitGraftedLeaves s shape).symm (x,z))
      y ∈ halfStoppedPrefixCell h c ∧
      prefixContextAddress c.val = nodeAddress s (embedLeafNode s mark) ∧
      crop (decode (c.val.plug .nil) y) = fillPatchLeaves s x red (fun i => decode (shape i) (z i)) := by
  let q := (splitGraftedLeaves s shape).symm (x,z)
  have hShape : c.val.plug .nil = graftLeafShapes s shape := by
    have he := graftLeafPrefix_plug s shape mark
    rw [hCtx]
    rwa [hNil] at he
  let y : Coordinates (c.val.plug .nil) := cast (congrArg Coordinates hShape.symm) q
  have hElim := coordinateCast_spec halfType.val _ _ hShape q
  have hIncoming : patchIncomingType (⟨s,red.map Sum.inr⟩ : PatchShape) = halfType.val := by
    have hnr : ¬ RootPortRed (⟨s,red.map Sum.inr⟩ : PatchShape) := by
      cases red <;> simp [RootPortRed]
    exact ite_eq_right hnr
  have hRoot : WP.V5.BC.Admissible halfType.val s x := by
    apply (legacy_admissible _ _ _).mpr
    apply strictAdmissible_admissible
    rw [← hIncoming]
    exact hCell.1
  have hWhole : WP.V5.BC.Admissible halfType.val (graftLeafShapes s shape) q := by
    have ha := admissible_splitGraftedLeaves halfType.val s shape q
    dsimp only at ha
    change WP.V5.BC.Admissible halfType.val (graftLeafShapes s shape) q ↔
      _ at ha
    rw [show splitGraftedLeaves s shape q = (x,z) from (splitGraftedLeaves s shape).apply_symm_apply _] at ha
    exact ha.mpr ⟨hRoot,fun i =>
      (legacy_admissible _ _ _).mpr (strictAdmissible_admissible _ _ _ (hSide i))⟩
  have hPatch : crop (decode (c.val.plug .nil) y) =
      fillPatchLeaves s x red (fun i => decode (shape i) (z i)) := by
    rw [hElim.1]
    refine crop_decode_grafted_black_cell s x red shape z hRed hCell (fun i hi => ?_)
    exact ⟨allPositive_positiveHead _ (strict_decode_allPositive _ _ _ (hSide i)),hHalf i hi⟩
  have hAddress : prefixContextAddress c.val = nodeAddress s (embedLeafNode s mark) :=
    (congrArg prefixContextAddress hCtx).trans (graftLeafPrefix_address s shape mark)
  have hp : blackPayloadAt (crop (decode (c.val.plug .nil) y)) (prefixContextAddress c.val) =
      some .nil := by
    rw [hPatch,hAddress,blackPayloadAt_fillPatchLeaves _ _ _ _ _ hMark]
    have hd (s : Shape) (hs : s = .nil) (a : Coordinates s) : decode s a = .nil := by
      subst s
      rfl
    exact congrArg some (hd _ hNil (z mark))
  exact ⟨hShape,halfStoppedPrefixCell_of_black_payload h c y (hElim.2.mpr hWhole) hp,hAddress,hPatch⟩

/-- The physical graft, with its chosen port carrying the terminal hole,
gives an actual stopped prefix cell. Every original colored angle and
complete sibling is recovered by the original crop. -/
theorem exists_actual_stopped_prefix_of_marked_black_graft (s : Shape) (x : Coordinates s)
    (red : Option (LeafNodeIndex s)) (shape : LeafNodeIndex s → Shape)
    (z : ∀ j, Coordinates (shape j)) (mark : LeafNodeIndex s)
    (hMark : red ≠ some mark) (hNil : shape mark = .nil)
    (hRed : ∀ i, red = some i → shape i = .nil)
    (hCell : BlobPatchCell ⟨s,red.map Sum.inr⟩ x)
    (hSide : ∀ i, StrictAdmissible (graftLeafIncoming halfType.val s x i) (shape i) (z i))
    (hHalf : ∀ i, red ≠ some i → incomingNonobtuse (decode (shape i) (z i))) :
    ∃ (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1)) (y : Coordinates (c.val.plug .nil)),
      y ∈ halfStoppedPrefixCell h c ∧
      prefixContextAddress c.val = nodeAddress s (embedLeafNode s mark) ∧
      crop (decode (c.val.plug .nil) y) = fillPatchLeaves s x red (fun i => decode (shape i) (z i)) := by
  let ctx := graftLeafPrefix s shape mark
  have hDepth : ctx.depth ≠ 0 := by
    cases s with
    | nil =>
      cases mark
      cases red with
      | none =>
        have hc := hCell.2.1
        simp [associatedCount_eq,redBit,BinaryTree.numNodes] at hc
      | some i => cases i; exact (hMark rfl).elim
    | node u l r =>
      cases u
      cases mark <;> simp [ctx,graftLeafPrefix,WP.V5.BC.PrefixContext.depth]
  obtain ⟨h,hh⟩ := Nat.exists_eq_succ_of_ne_zero hDepth
  let c : WP.V5.BC.PrefixIndex (h+1) := ⟨ctx,hh⟩
  obtain ⟨hs,hy,ha,hcrop⟩ :=
    actual_stopped_graft_coordinates h c s x red shape z mark hMark hNil hRed hCell hSide hHalf rfl
  exact ⟨h,c,cast (congrArg Coordinates hs.symm) ((splitGraftedLeaves s shape).symm (x,z)),hy,ha,hcrop⟩

end WP.V5.Brownian.BC.OrdinaryOffspring
