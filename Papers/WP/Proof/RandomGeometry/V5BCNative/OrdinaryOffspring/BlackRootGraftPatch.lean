import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftCoordinates
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftCrop
import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalPort.Patch
import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.AngleTree

/-! Attach the complete finite forest to the ordinary black-root angular
cell using its exact optional red leaf and original boundary positions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open MeasureTheory CodeCoordinates
open Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentCuts ComponentOriginal
open WP.V5.Brownian.BC.Geometry TerminalPort

private def leftRedLeaf {L R : Type*} : Option (L ⊕ R) → Option L
  | some (.inl i) => some i
  | _ => none

private def rightRedLeaf {L R : Type*} : Option (L ⊕ R) → Option R
  | some (.inr i) => some i
  | _ => none

/-- The actual original whole branch at every black leaf, and the original
genuine red leaf at its retained index if present. -/
def fillPatchLeaves : (s : Shape) → Coordinates s → Option (LeafNodeIndex s) →
    (LeafNodeIndex s → AngleTree) → CroppedTree
  | .nil, _, none, children => .blackLeaf (children ())
  | .nil, _, some _, _ => .redLeaf
  | .node () l r, x, red, children => .cubic (firstAngles l r x)
      (fillPatchLeaves l (leftCoordinates l r x) (leftRedLeaf red) (fun j => children (Sum.inl j)))
      (fillPatchLeaves r (rightCoordinates l r x) (rightRedLeaf red) (fun j => children (Sum.inr j)))

/-- Exact recovery of every angular coordinate and the red index of the
input physical black-root patch. -/
theorem cropData_fillPatchLeaves (s : Shape) (x : Coordinates s) (red : Option (LeafNodeIndex s))
    (children : LeafNodeIndex s → AngleTree) :
    cropData (fillPatchLeaves s x red children) = ⟨s,x,red⟩ := by
  induction s with
  | nil =>
    cases red with
    | none =>
      refine Sigma.ext ?_ ?_
      · rfl
      · apply heq_of_eq
        apply Prod.ext
        · change _ = x
          funext i
          exact Fin.elim0 i
        · rfl
    | some i =>
      cases i
      refine Sigma.ext ?_ ?_
      · rfl
      · apply heq_of_eq
        apply Prod.ext
        · change _ = x
          funext i
          exact Fin.elim0 i
        · rfl
  | node u l r hl hr =>
    cases u
    change cropData (.cubic (firstAngles l r x)
      (fillPatchLeaves l (leftCoordinates l r x) (leftRedLeaf red) (fun j => children (Sum.inl j)))
      (fillPatchLeaves r (rightCoordinates l r x) (rightRedLeaf red) (fun j => children (Sum.inr j)))) = _
    rw [cropData_cubic,hl,hr]
    refine Sigma.ext ?_ ?_
    · rfl
    · apply heq_of_eq
      refine Prod.ext ?_ ?_
      · change (WP.V5.BC.splitBranch l r).symm
          (firstAngles l r x,leftCoordinates l r x,rightCoordinates l r x) = x
        exact (congrArg (WP.V5.BC.splitBranch l r).symm
          (WP.V5.BC.splitBranch_apply l r x).symm).trans
            ((WP.V5.BC.splitBranch l r).symm_apply_apply x)
      · cases red with
        | none => rfl
        | some i => cases i <;> rfl

private theorem retainedRedLeaves_fillPatchLeaves (s : Shape) (x : Coordinates s)
    (red : Option (LeafNodeIndex s)) (children : LeafNodeIndex s → AngleTree) :
    retainedRedLeaves (fillPatchLeaves s x red children) = if red.isSome then 1 else 0 := by
  induction s with
  | nil => cases red <;> rfl
  | node u l r hl hr =>
    cases u
    change retainedRedLeaves (fillPatchLeaves l (leftCoordinates l r x) (leftRedLeaf red)
      (fun j => children (Sum.inl j))) +
      retainedRedLeaves (fillPatchLeaves r (rightCoordinates l r x) (rightRedLeaf red)
        (fun j => children (Sum.inr j))) = _
    rw [hl,hr]
    cases red with
    | none => rfl
    | some i => cases i <;> rfl

private theorem goodFrontier_fillPatchLeaves (s : Shape) (x : Coordinates s)
    (red : Option (LeafNodeIndex s)) (children : LeafNodeIndex s → AngleTree)
    (hChildren : ∀ i, red ≠ some i → positiveHead (children i) ∧ incomingNonobtuse (children i)) :
    GoodFrontier (fillPatchLeaves s x red children) := by
  induction s with
  | nil =>
    cases red with
    | none => exact hChildren () (by simp)
    | some i => trivial
  | node u l r hl hr =>
    cases u
    change GoodFrontier (fillPatchLeaves l (leftCoordinates l r x) (leftRedLeaf red)
      (fun j => children (Sum.inl j))) ∧
      GoodFrontier (fillPatchLeaves r (rightCoordinates l r x) (rightRedLeaf red)
        (fun j => children (Sum.inr j)))
    constructor
    · apply hl
      intro i hi
      apply hChildren (Sum.inl i)
      rintro rfl
      exact hi rfl
    · apply hr
      intro i hi
      apply hChildren (Sum.inr i)
      rintro rfl
      exact hi rfl

/-- Every admissible ordinary angular patch with its full black finite
forest reconstructs a genuine tree whose original crop recovers that
patch exactly, including every original saved subtree. -/
theorem original_black_cell_graft_crop (s : Shape) (x : Coordinates s)
    (red : Option (LeafNodeIndex s)) (children : LeafNodeIndex s → AngleTree)
    (hc : BlobPatchCell ⟨s,red.map Sum.inr⟩ x)
    (hChildren : ∀ i, red ≠ some i → positiveHead (children i) ∧ incomingNonobtuse (children i)) :
    crop (restore (fillPatchLeaves s x red children)) = fillPatchLeaves s x red children := by
  let c := fillPatchLeaves s x red children
  have hSeed : candidateSeed c false = (⟨⟨s,red.map Sum.inr⟩,x⟩ : RootBlobSeed) :=
    congrArg (seedOfCropData false) (cropData_fillPatchLeaves s x red children)
  have hCell : BlobPatchCell (candidatePatch c false) (candidateAngles c false) := by
    change (fun d : RootBlobSeed => BlobPatchCell d.1 d.2) (candidateSeed c false)
    rwa [hSeed]
  have hRed : retainedRedLeaves c ≤ 1 := by
    rw [retainedRedLeaves_fillPatchLeaves]
    split <;> omega
  exact crop_restore_of_black_patch_cell c hRed (goodFrontier_fillPatchLeaves s x red children hChildren) hCell


/-- Every actual black leaf of an admissible ordinary patch has the
nonobtuse attachment type required by the exact critical branch law. -/
theorem ordinary_black_patch_graftLeafIncoming_le_half (θ : ℝ) (s : Shape) (x : Coordinates s)
    (red : Option (LeafNodeIndex s)) (hc : BlobPatchCell ⟨s,red.map Sum.inr⟩ x)
    (i : LeafNodeIndex s) (hi : red ≠ some i) :
    graftLeafIncoming θ s x i ≤ Real.pi/2 := by
  let c := fillPatchLeaves s x red (fun _ => .nil)
  have hCrop : crop (restore c) = c :=
    original_black_cell_graft_crop s x red _ hc (fun _ _ => ⟨trivial,trivial⟩)
  have hCount : retainedRedLeaves c ≤ 1 := by
    dsimp only [c]
    rw [retainedRedLeaves_fillPatchLeaves]
    split <;> omega
  let P (p : Σ s : Shape, Coordinates s × Option (LeafNodeIndex s)) :=
    ∀ j : LeafNodeIndex p.1, p.2.2 ≠ some j → graftLeafIncoming θ p.1 p.2.1 j ≤ Real.pi/2
  have hP : P (cropData (crop (restore c))) := by
    intro j hj
    apply graftLeafIncoming_crop_black_le_half θ (restore c) j
    intro hRed
    have hBound : retainedRedLeaves (crop (restore c)) ≤ 1 := by rwa [hCrop]
    exact hj (firstRed_complete _ hBound j hRed)
  rw [hCrop] at hP
  have he : cropData c = ⟨s,x,red⟩ := cropData_fillPatchLeaves s x red _
  rw [he] at hP
  exact hP i hi

/-- The full angle tree of the grafted coordinate cell is the literal
restoration of those complete branches at their true original slots. -/
theorem restore_fillPatchLeaves_eq_decode (s : Shape) (x : Coordinates s)
    (red : Option (LeafNodeIndex s)) (shape : LeafNodeIndex s → Shape)
    (z : ∀ i, Coordinates (shape i)) (hRed : ∀ i, red = some i → shape i = .nil) :
    restore (fillPatchLeaves s x red (fun i => decode (shape i) (z i))) =
      decode (graftLeafShapes s shape) ((splitGraftedLeaves s shape).symm (x,z)) := by
  induction s with
  | nil =>
    change restore (fillPatchLeaves .nil x red (fun i => decode (shape i) (z i))) =
      decode (shape ()) (z ())
    cases red with
    | none => rfl
    | some i =>
      cases i
      have he := hRed () rfl
      change (.nil : AngleTree) = decode (shape ()) (z ())
      have hd (s : Shape) (hs : s = .nil) (y : Coordinates s) : decode s y = .nil := by
        subst s
        rfl
      exact (hd _ he (z ())).symm
  | node u l r hl hr =>
    cases u
    let sl : LeafNodeIndex l → Shape := fun j => shape (Sum.inl j)
    let sr : LeafNodeIndex r → Shape := fun j => shape (Sum.inr j)
    let xl := leftCoordinates l r x
    let xr := rightCoordinates l r x
    let zl (j : LeafNodeIndex l) := z (Sum.inl j)
    let zr (j : LeafNodeIndex r) := z (Sum.inr j)
    let gl := (splitGraftedLeaves l sl).symm (xl,zl)
    let gr := (splitGraftedLeaves r sr).symm (xr,zr)
    have hlRed (i : LeafNodeIndex l) (hi : leftRedLeaf red = some i) : sl i = .nil := by
      apply hRed (Sum.inl i)
      cases red with
      | none => cases hi
      | some j =>
        cases j with
        | inl j => exact congrArg (fun i => some (Sum.inl i)) (Option.some.inj hi)
        | inr j => cases hi
    have hrRed (i : LeafNodeIndex r) (hi : rightRedLeaf red = some i) : sr i = .nil := by
      apply hRed (Sum.inr i)
      cases red with
      | none => cases hi
      | some j =>
        cases j with
        | inl j => cases hi
        | inr j => exact congrArg (fun i => some (Sum.inr i)) (Option.some.inj hi)
    change BinaryTree.node (firstAngles l r x)
        (restore (fillPatchLeaves l xl (leftRedLeaf red) (fun i => decode (sl i) (zl i))))
        (restore (fillPatchLeaves r xr (rightRedLeaf red) (fun i => decode (sr i) (zr i)))) =
      decode (.node () (graftLeafShapes l sl) (graftLeafShapes r sr))
        ((WP.V5.BC.splitBranch _ _).symm (firstAngles l r x,gl,gr))
    rw [hl xl (leftRedLeaf red) sl zl hlRed,hr xr (rightRedLeaf red) sr zr hrRed]
    exact (decode_joinCell _ ⟨_,gl⟩ ⟨_,gr⟩).symm

/-- The actual grafted source cell crops to precisely the original
colored seed and all its cut-off complete trees. -/
theorem crop_decode_grafted_black_cell (s : Shape) (x : Coordinates s)
    (red : Option (LeafNodeIndex s)) (shape : LeafNodeIndex s → Shape)
    (z : ∀ i, Coordinates (shape i)) (hRed : ∀ i, red = some i → shape i = .nil)
    (hc : BlobPatchCell ⟨s,red.map Sum.inr⟩ x)
    (hChildren : ∀ i, red ≠ some i → positiveHead (decode (shape i) (z i)) ∧
      incomingNonobtuse (decode (shape i) (z i))) :
    crop (decode (graftLeafShapes s shape) ((splitGraftedLeaves s shape).symm (x,z))) =
      fillPatchLeaves s x red (fun i => decode (shape i) (z i)) := by
  rw [← restore_fillPatchLeaves_eq_decode s x red shape z hRed]
  exact original_black_cell_graft_crop s x red _ hc hChildren


/-- In an actual nontrivial patch with a retained incoming red leaf,
cropping the full down-side tree recovers every original black child. -/
theorem crop_decode_grafted_red_head_cell (s : Shape) (x : Coordinates s) (hShape : s ≠ .nil)
    (shape : LeafNodeIndex s → Shape) (z : ∀ i, Coordinates (shape i))
    (hc : BlobPatchCell ⟨s, some (.inl ())⟩ x)
    (hChildren : ∀ i, positiveHead (decode (shape i) (z i)) ∧
      incomingNonobtuse (decode (shape i) (z i))) :
    crop (decode (graftLeafShapes s shape) ((splitGraftedLeaves s shape).symm (x,z))) =
      fillPatchLeaves s x none (fun i => decode (shape i) (z i)) := by
  let a (i : LeafNodeIndex s) := decode (shape i) (z i)
  let c := fillPatchLeaves s x none a
  have hSeed : candidateSeed c true = (⟨⟨s, some (.inl ())⟩,x⟩ : RootBlobSeed) :=
    congrArg (seedOfCropData true) (cropData_fillPatchLeaves s x none a)
  have hCell : BlobPatchCell (candidatePatch c true) (candidateAngles c true) := by
    change (fun d : RootBlobSeed => BlobPatchCell d.1 d.2) (candidateSeed c true)
    rwa [hSeed]
  have hCount : retainedRedLeaves c = 0 := retainedRedLeaves_fillPatchLeaves s x none a
  have hHead : physicalNode c (nodeRootIndex (skeletonCell c).1) := by
    cases s with
    | nil => exact (hShape rfl).elim
    | node u l r => cases u; exact trivial
  have hG := goodFrontier_fillPatchLeaves s x none a (fun i _ => hChildren i)
  rw [← restore_fillPatchLeaves_eq_decode s x none shape z (by simp)]
  exact crop_restore_of_patch_head_cell c true (hCount ▸ Nat.zero_le 1) (fun _ => hCount)
    hG hCell hHead

/-- At any black original leaf address, the restored crop reads the full
attached finite child, including the physical nil branch. -/
theorem blackPayloadAt_fillPatchLeaves (s : Shape) (x : Coordinates s)
    (red : Option (LeafNodeIndex s)) (children : LeafNodeIndex s → AngleTree)
    (i : LeafNodeIndex s) (hi : red ≠ some i) :
    blackPayloadAt (fillPatchLeaves s x red children) (nodeAddress s (embedLeafNode s i)) =
      some (children i) := by
  induction s with
  | nil =>
    cases i
    cases red with
    | none => rfl
    | some j => cases j; exact (hi rfl).elim
  | node u l r hl hr =>
    cases u
    cases i with
    | inl i =>
      exact hl (leftCoordinates l r x) (leftRedLeaf red) (fun j => children (Sum.inl j)) i (fun he => by
        cases red with
        | none => cases he
        | some j =>
          cases j with
          | inl j => exact hi (congrArg (fun k => some (Sum.inl k)) (Option.some.inj he))
          | inr j => cases he)
    | inr i =>
      exact hr (rightCoordinates l r x) (rightRedLeaf red) (fun j => children (Sum.inr j)) i (fun he => by
        cases red with
        | none => cases he
        | some j =>
          cases j with
          | inl j => cases he
          | inr j => exact hi (congrArg (fun k => some (Sum.inr k)) (Option.some.inj he)))

-- The left and right projections retain the unique original red vertex.
private theorem fillPatchLeaves_cubic_red
    (ab : ℝ × ℝ) (l r : CroppedTree) (hRed : retainedRedLeaves (.cubic ab l r) ≤ 1) :
    leftRedLeaf (firstRed (.cubic ab l r)) = firstRed l ∧
      rightRedLeaf (firstRed (.cubic ab l r)) = firstRed r := by
  have hFirst : firstRed (.cubic ab l r) = (match firstRed l with
      | some i => some (Sum.inl i)
      | none => (firstRed r).map Sum.inr) := rfl
  rw [hFirst]
  change retainedRedLeaves l + retainedRedLeaves r ≤ 1 at hRed
  have hL : retainedRedLeaves l ≤ 1 := by omega
  cases hl : firstRed l with
  | none => cases hr : firstRed r <;> exact ⟨rfl,rfl⟩
  | some i =>
    have hOne := firstRed_count l hL
    rw [hl] at hOne
    have hr : firstRed r = none := (firstRed_none_iff r).mpr (by
      simp only [Option.isSome_some,ite_true] at hOne
      omega)
    exact ⟨rfl,hr.symm⟩

/-- The original cropped tree is recovered, down to every complete cut
payload, by grafting its actual recorded skeleton data at the same leaves. -/
theorem fillPatchLeaves_of_actual_crop (c : CroppedTree) (hRed : retainedRedLeaves c ≤ 1) :
    fillPatchLeaves (skeletonCell c).1 (skeletonCell c).2 (firstRed c)
      (fun j => (blackPayloadAt c (nodeAddress (skeletonCell c).1
        (embedLeafNode (skeletonCell c).1 j))).getD .nil) = c := by
  induction c with
  | redLeaf => rfl
  | blackLeaf t => rfl
  | cubic ab l r hl hr =>
    let sl := (skeletonCell l).1
    let sr := (skeletonCell r).1
    let xl := (skeletonCell l).2
    let xr := (skeletonCell r).2
    let x := (WP.V5.BC.splitBranch sl sr).symm (ab,xl,xr)
    let red := firstRed (.cubic ab l r)
    let t (j : LeafNodeIndex (.node () sl sr)) :=
      (blackPayloadAt (.cubic ab l r) (nodeAddress (.node () sl sr)
        (embedLeafNode (.node () sl sr) j))).getD .nil
    change fillPatchLeaves (.node () sl sr) x red t = .cubic ab l r
    have hBranch := fillPatchLeaves_cubic_red ab l r hRed
    change retainedRedLeaves l + retainedRedLeaves r ≤ 1 at hRed
    unfold fillPatchLeaves
    dsimp only [x]
    rw [packed_first,packed_left,packed_right]
    change CroppedTree.cubic ab
      (fillPatchLeaves sl xl (leftRedLeaf red) (fun j => t (Sum.inl j)))
      (fillPatchLeaves sr xr (rightRedLeaf red) (fun j => t (Sum.inr j))) = _
    rw [hBranch.1,hBranch.2]
    exact congrArg₂ (CroppedTree.cubic ab) (hl (by omega)) (hr (by omega))

/-- Recovery of the original complete angle tree from its original cut
component and all complete black descendant branches. -/
theorem restore_fillPatchLeaves_of_actual_crop (t : AngleTree) (ht : allPositive t) :
    let c := crop t
    restore (fillPatchLeaves (skeletonCell c).1 (skeletonCell c).2 (firstRed c)
      (fun j => (blackPayloadAt c (nodeAddress (skeletonCell c).1
        (embedLeafNode (skeletonCell c).1 j))).getD .nil)) = t := by
  intro c
  rw [fillPatchLeaves_of_actual_crop c (crop_red_bound t ht).1]
  exact restore_crop t

/-- A fixed retained angular skeleton reads every actual finite payload
measurably from the supplied original Borel child trees. -/
theorem measurable_blackPayloadAt_fillPatchLeaves {A : Type*} [MeasurableSpace A]
    (s : Shape) (x : A → Coordinates s) (red : Option (LeafNodeIndex s))
    (children : LeafNodeIndex s → A → AngleTree) (hc : ∀ j, Measurable (children j))
    (path : List Bool) :
    Measurable (fun q => blackPayloadAt (fillPatchLeaves s (x q) red (fun j => children j q)) path) := by
  induction s generalizing path with
  | nil =>
    cases red with
    | some i => exact measurable_const
    | none =>
      cases path with
      | nil => exact measurable_some.comp (hc ())
      | cons b tail => exact measurable_const
  | node u l r hl hr =>
    cases u
    cases path with
    | nil => exact measurable_const
    | cons b tail =>
      cases b
      · exact hl (fun q => leftCoordinates l r (x q)) (leftRedLeaf red)
          (fun j => children (Sum.inl j)) (fun j => hc (Sum.inl j)) tail
      · exact hr (fun q => rightCoordinates l r (x q)) (rightRedLeaf red)
          (fun j => children (Sum.inr j)) (fun j => hc (Sum.inr j)) tail

end WP.V5.Brownian.BC.OrdinaryOffspring
