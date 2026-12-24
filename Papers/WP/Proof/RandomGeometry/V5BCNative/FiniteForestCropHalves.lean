import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestNonrightAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftPartition

/-! The original crop carries the complete descendant at each black
frontier. Away from the null right-angle equalities these descendants are
strictly admissible at their original half-type seam. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot ComponentPruning ComponentPatch
open ComponentOriginal TerminalPort OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry

private def noRightAngleTree : AngleTree → Prop :=
  BinaryTree.rec True (fun ab _ _ L R =>
    ab.1 ≠ Real.pi / 2 ∧ ab.2 ≠ Real.pi / 2 ∧ ab.1 + ab.2 ≠ Real.pi / 2 ∧ L ∧ R)

private theorem noRightAngleTree_pack (t : AngleTree) :
    noRightAngleTree t ↔ noRightCubicAngles (packAngleTree t) := by
  induction t with
  | nil =>
    exact ⟨fun _ c => Empty.elim c,fun _ => trivial⟩
  | node ab l r hL hR =>
    let s := (packAngleTree l).1
    let t := (packAngleTree r).1
    let x := (packAngleTree l).2
    let y := (packAngleTree r).2
    let z := (WP.V5.BC.splitBranch s t).symm (ab,x,y)
    change (ab.1 ≠ Real.pi / 2 ∧ ab.2 ≠ Real.pi / 2 ∧ ab.1 + ab.2 ≠ Real.pi / 2 ∧
        noRightAngleTree l ∧ noRightAngleTree r) ↔
      noRightCubicAngles ⟨.node () s t,z⟩
    have hRoot : firstAngles s t z = ab := packed_first s t ab x y
    have hLeft : leftCoordinates s t z = x := packed_left s t ab x y
    have hRight : rightCoordinates s t z = y := packed_right s t ab x y
    rw [hL,hR]
    constructor
    · rintro ⟨ha,hb,hab,hl,hr⟩ (u | (i | i))
      · change (firstAngles s t z).1 ≠ _ ∧ (firstAngles s t z).2 ≠ _ ∧
          (firstAngles s t z).1 + (firstAngles s t z).2 ≠ _
        rw [hRoot]
        exact ⟨ha,hb,hab⟩
      · simpa only [noRightCubicAngles,cubicAngles,Sum.elim_inl,Sum.elim_inr,hLeft] using hl i
      · simpa only [noRightCubicAngles,cubicAngles,Sum.elim_inl,Sum.elim_inr,hRight] using hr i
    · intro h
      have hRoot' := h (.inl ())
      change (firstAngles s t z).1 ≠ _ ∧ (firstAngles s t z).2 ≠ _ ∧
        (firstAngles s t z).1 + (firstAngles s t z).2 ≠ _ at hRoot'
      rw [hRoot] at hRoot'
      refine ⟨hRoot'.1,hRoot'.2.1,hRoot'.2.2,?_,?_⟩
      · intro i
        have hi := h (.inr (.inl i))
        simpa only [noRightCubicAngles,cubicAngles,Sum.elim_inl,Sum.elim_inr,hLeft] using hi
      · intro i
        have hi := h (.inr (.inr i))
        simpa only [noRightCubicAngles,cubicAngles,Sum.elim_inl,Sum.elim_inr,hRight] using hi

private theorem noRightAngleTree_blackPayload_of_restore (c : CroppedTree)
    (h : noRightAngleTree (restore c)) (a : List Bool) :
    noRightAngleTree ((blackPayloadAt c a).getD .nil) := by
  induction c generalizing a with
  | redLeaf => trivial
  | blackLeaf t =>
    cases a with
    | nil => exact h
    | cons b a => trivial
  | cubic ab l r hl hr =>
    cases a with
    | nil => trivial
    | cons b a =>
      cases b
      · exact hl h.2.2.2.1 a
      · exact hr h.2.2.2.2 a

theorem noRightCubicAngles_croppedLeafCell (t : AngleTree)
    (h : noRightCubicAngles (packAngleTree t)) (i : LeafNodeIndex (skeletonCell (crop t)).1) :
    noRightCubicAngles (croppedLeafCell (crop t) i) := by
  unfold croppedLeafCell
  apply (noRightAngleTree_pack _).mp
  apply noRightAngleTree_blackPayload_of_restore
  rw [restore_crop]
  exact (noRightAngleTree_pack t).mpr h

private theorem rootOpposite_le_half_of_incoming (t : AngleTree) (h : incomingNonobtuse t) :
    rootOpposite (packAngleTree t).1 (packAngleTree t).2 ≤ Real.pi / 2 := by
  cases t with
  | nil =>
    change (0 : ℝ) ≤ Real.pi / 2
    positivity
  | node ab l r =>
    let s := (packAngleTree l).1
    let t := (packAngleTree r).1
    let z := (WP.V5.BC.splitBranch s t).symm (ab,(packAngleTree l).2,(packAngleTree r).2)
    change Real.pi / 2 ≤ ab.1 + ab.2 at h
    change rootOpposite (.node () s t) z ≤ Real.pi / 2
    rw [rootOpposite_node,packed_first]
    linarith

private theorem rootOpposite_ne_half_of_noRight (s : Shape) (x : Coordinates s)
    (h : noRightCubicAngles ⟨s, x⟩) : rootOpposite s x ≠ Real.pi / 2 := by
  cases s with
  | nil =>
    change (0 : ℝ) ≠ Real.pi / 2
    exact ne_of_lt (by positivity)
  | node u l r =>
    cases u
    have h' := (h (.inl ())).2.2
    change (firstAngles l r x).1 + (firstAngles l r x).2 ≠ Real.pi / 2 at h'
    rw [rootOpposite_node]
    exact fun hh => h' (by linarith)

theorem strictHalf_of_incomingNonobtuse (t : FiniteTree) (hx : StrictAdmissible 0 t.1 t.2)
    (hn : noRightCubicAngles t) (hi : incomingNonobtuse (decode t.1 t.2)) :
    StrictAdmissible (Real.pi / 2) t.1 t.2 := by
  have hb := rootOpposite_le_half_of_incoming _ hi
  rw [pack_decode] at hb
  have hh := lt_of_le_of_ne hb (rootOpposite_ne_half_of_noRight t.1 t.2 hn)
  exact (strict_root_iff _ _ _).mpr ⟨by positivity,by linarith [Real.pi_pos],hx,by linarith⟩

/-- Every complete child at the actual retained frontier has the original
strict half-type law's angular support. The retained red leaf has the
unique empty coordinates, so the assertion includes it as well. -/
theorem strictHalf_croppedLeafCell (t : AngleTree) (θ : ℝ)
    (hx : StrictAdmissible θ (packAngleTree t).1 (packAngleTree t).2)
    (hn : noRightCubicAngles (packAngleTree t)) (i : LeafNodeIndex (skeletonCell (crop t)).1) :
    StrictAdmissible (Real.pi / 2) (croppedLeafCell (crop t) i).1
      (croppedLeafCell (crop t) i).2 := by
  let c := crop t
  let s := (skeletonCell c).1
  let x := (skeletonCell c).2
  let shape := fun j => (croppedLeafCell c j).1
  let data := fun j => (croppedLeafCell c j).2
  have ht : allPositive t := by
    rw [← decode_pack t]
    exact strict_decode_allPositive _ _ _ hx
  have hg : packAngleTree t =
      (⟨graftLeafShapes s shape,(splitGraftedLeaves s shape).symm (x,data)⟩ : FiniteTree) :=
    pack_actual_tree_eq_grafted_leaf_cells t ht
  have hx' := (congrArg (fun p : FiniteTree => StrictAdmissible θ p.1 p.2) hg).mp hx
  have hs := strictAdmissible_grafted_children θ s shape _ hx'
  rw [(splitGraftedLeaves s shape).apply_symm_apply] at hs
  exact strictHalf_of_incomingNonobtuse (croppedLeafCell c i) (strict_free _ _ _ (hs i))
    (noRightCubicAngles_croppedLeafCell t hn i)
    (incomingNonobtuse_croppedLeafCell c (goodFrontier_crop t ht) i)

private theorem noRightAngleTree_skeleton_of_restore (c : CroppedTree)
    (h : noRightAngleTree (restore c)) : noRightAngleTree (skeleton c) := by
  induction c with
  | redLeaf => trivial
  | blackLeaf _ => trivial
  | cubic ab l r hl hr =>
    exact ⟨h.1,h.2.1,h.2.2.1,hl h.2.2.2.1,hr h.2.2.2.2⟩

theorem noRightCubicAngles_skeleton_crop (t : AngleTree)
    (h : noRightCubicAngles (packAngleTree t)) :
    noRightCubicAngles (skeletonCell (crop t)) := by
  apply (noRightAngleTree_pack _).mp
  apply noRightAngleTree_skeleton_of_restore
  rw [restore_crop]
  exact (noRightAngleTree_pack t).mpr h

theorem rootHeadIncomingRed_false_of_strictHalf (t : FiniteTree)
    (h : StrictAdmissible (Real.pi / 2) t.1 t.2) :
    rootHeadIncomingRed (decode t.1 t.2) = false := by
  have hOpp := strict_root_sum t.1 _ t.2 h
  have hIncoming : incomingNonobtuse (decode t.1 t.2) := by
    rcases t with ⟨s,x⟩
    cases s with
    | nil => trivial
    | node u l r =>
      cases u
      change Real.pi / 2 ≤ (firstAngles l r x).1 + (firstAngles l r x).2
      change Real.pi / 2 + rootOpposite (.node () l r) x < Real.pi at hOpp
      rw [rootOpposite_node] at hOpp
      linarith
  simp [rootHeadIncomingRed,hIncoming]

end WP.V5.Brownian.BC.FiniteForestCoding
