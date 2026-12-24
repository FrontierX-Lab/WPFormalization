import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftCoordinates
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.MarkedBlackRootPrefixDensity

/-! The terminal hole in the original stopped-prefix context is the selected
leaf of the same grafted patch. The exact prefix weight excludes the one
continuing child and counts every actual other leaf. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot hiding halfType
open Common CyclicReroot FirstRecordExact FixedCutProduct FirstCut FirstHalfFactor ComponentPruning
open WP.V5.Brownian.BC.Geometry TerminalPort
open scoped BigOperators

/-- The original finite spine context stopping immediately before the
selected original leaf. Every side shape is the full actual graft. -/
def graftLeafPrefix : (s : Shape) → (LeafNodeIndex s → Shape) →
    LeafNodeIndex s → WP.V5.BC.PrefixContext Unit
  | .nil, _, _ => .hole
  | .node () l r, t, .inl i => .left () (graftLeafShapes r (fun j => t (Sum.inr j)))
      (graftLeafPrefix l (fun j => t (Sum.inl j)) i)
  | .node () l r, t, .inr i => .right () (graftLeafShapes l (fun j => t (Sum.inl j)))
      (graftLeafPrefix r (fun j => t (Sum.inr j)) i)

theorem graftLeafPrefix_plug (s : Shape) (t : LeafNodeIndex s → Shape) (i : LeafNodeIndex s) :
    (graftLeafPrefix s t i).plug (t i) = graftLeafShapes s t := by
  induction s with
  | nil => cases i; rfl
  | node u l r hl hr =>
    cases u
    cases i with
    | inl i =>
      exact congrArg (fun L => BinaryTree.node () L (graftLeafShapes r (fun j => t (Sum.inr j))))
        (hl (fun j => t (Sum.inl j)) i)
    | inr i =>
      exact congrArg (fun R => BinaryTree.node () (graftLeafShapes l (fun j => t (Sum.inl j))) R)
        (hr (fun j => t (Sum.inr j)) i)

theorem graftLeafShapes_numLeaves (s : Shape) (t : LeafNodeIndex s → Shape) :
    (graftLeafShapes s t).numLeaves = ∑ i, (t i).numLeaves := by
  induction s with
  | nil =>
    change (t ()).numLeaves = ∑ i : Unit, (t i).numLeaves
    simp only [Fintype.sum_unique]
  | node u l r hl hr =>
    cases u
    change (graftLeafShapes l (fun j => t (Sum.inl j))).numLeaves +
      (graftLeafShapes r (fun j => t (Sum.inr j))).numLeaves =
        ∑ j : LeafNodeIndex l ⊕ LeafNodeIndex r, (t j).numLeaves
    rw [Fintype.sum_sum_type,hl,hr]

open Classical in
/-- The scalar leaf weight of the original stopped prefix is exactly the
total of the untouched complete branches and the possible retained
red leaf. Only the actual marked leaf is omitted. -/
theorem graftLeafPrefix_sideLeaves (s : Shape) (t : LeafNodeIndex s → Shape) (i : LeafNodeIndex s) :
    (graftLeafPrefix s t i).sideLeaves = ∑ j ∈ (Finset.univ.erase i), (t j).numLeaves := by
  classical
  apply Nat.add_right_cancel (m := (t i).numLeaves)
  calc
    _ = ((graftLeafPrefix s t i).plug (t i)).numLeaves := (WP.V5.BC.PrefixContext.plug_numLeaves _ _).symm
    _ = ∑ j, (t j).numLeaves := by rw [graftLeafPrefix_plug,graftLeafShapes_numLeaves]
    _ = _ := (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm

/-- The literal sequence of directions to the context's terminal hole. -/
def prefixContextAddress : WP.V5.BC.PrefixContext Unit → List Bool
  | .hole => []
  | .left _ _ c => false :: prefixContextAddress c
  | .right _ _ c => true :: prefixContextAddress c

theorem graftLeafPrefix_address (s : Shape) (t : LeafNodeIndex s → Shape) (i : LeafNodeIndex s) :
    prefixContextAddress (graftLeafPrefix s t i) = nodeAddress s (embedLeafNode s i) := by
  induction s with
  | nil => cases i; rfl
  | node u l r hl hr =>
    cases u
    cases i with
    | inl i => exact congrArg (false :: ·) (hl (fun j => t (Sum.inl j)) i)
    | inr i => exact congrArg (true :: ·) (hr (fun j => t (Sum.inr j)) i)

/-- The complete finite shape and its literal marked leaf determine the
original finite context uniquely. -/
theorem prefixContext_eq_of_plug_and_address (c d : WP.V5.BC.PrefixContext Unit)
    (hTree : c.plug .nil = d.plug .nil)
    (hAddress : prefixContextAddress c = prefixContextAddress d) : c = d := by
  induction c generalizing d with
  | hole =>
    cases d with
    | hole => rfl
    | left u s d => cases hAddress
    | right u s d => cases hAddress
  | left u s c ih =>
    cases u
    cases d with
    | hole => cases hAddress
    | right u t d => cases hAddress
    | left u t d =>
      cases u
      have ht : BinaryTree.node () (c.plug .nil) s = BinaryTree.node () (d.plug .nil) t := hTree
      obtain ⟨_,hChildren,hSides⟩ := BinaryTree.node.inj ht
      have hp : false :: prefixContextAddress c = false :: prefixContextAddress d := hAddress
      rw [ih d hChildren (List.cons.inj hp).2,hSides]
  | right u s c ih =>
    cases u
    cases d with
    | hole => cases hAddress
    | left u t d => cases hAddress
    | right u t d =>
      cases u
      have ht : BinaryTree.node () s (c.plug .nil) = BinaryTree.node () t (d.plug .nil) := hTree
      obtain ⟨_,hSides,hChildren⟩ := BinaryTree.node.inj ht
      have hp : true :: prefixContextAddress c = true :: prefixContextAddress d := hAddress
      rw [ih d hChildren (List.cons.inj hp).2,hSides]

/-- In a fixed stopped cell the actual graft with the same complete shape
and the same selected leaf gives the original context, including its
original side shapes. -/
theorem graftLeafPrefix_eq_of_complete_shape (c : WP.V5.BC.PrefixContext Unit)
    (s : Shape) (t : LeafNodeIndex s → Shape) (i : LeafNodeIndex s) (hi : t i = .nil)
    (hTree : graftLeafShapes s t = c.plug .nil)
    (hAddress : nodeAddress s (embedLeafNode s i) = prefixContextAddress c) :
    graftLeafPrefix s t i = c := by
  apply prefixContext_eq_of_plug_and_address
  · calc
      (graftLeafPrefix s t i).plug .nil = (graftLeafPrefix s t i).plug (t i) :=
        congrArg (graftLeafPrefix s t i).plug hi.symm
      _ = graftLeafShapes s t := graftLeafPrefix_plug s t i
      _ = c.plug .nil := hTree
  · rw [graftLeafPrefix_address,hAddress]

private theorem prefixContextAddress_unpack (c : WP.V5.BC.PrefixContext Unit)
    (x : Coordinates (c.plug .nil)) :
    List.ofFn (fun j : Fin c.depth => !((unpackPrefix c x) j).1) = prefixContextAddress c := by
  induction c with
  | hole => rfl
  | left u s c ih =>
    cases u
    simp only [WP.V5.BC.PrefixContext.depth,List.ofFn_succ,unpackPrefix,Fin.cons_zero,
      Fin.cons_succ,Bool.not_true,prefixContextAddress]
    exact congrArg (false :: ·) (ih ((WP.V5.BC.splitBranch (c.plug .nil) s x).2.1))
  | right u s c ih =>
    cases u
    simp only [WP.V5.BC.PrefixContext.depth,List.ofFn_succ,unpackPrefix,Fin.cons_zero,
      Fin.cons_succ,Bool.not_false,prefixContextAddress]
    exact congrArg (true :: ·) (ih ((WP.V5.BC.splitBranch s (c.plug .nil) x).2.2))

private theorem prefixContextAddress_legacyCell {n : ℕ} (c : WP.V5.BC.PrefixIndex n)
    (x : Coordinates (c.val.plug .nil)) :
    List.ofFn (fun j : Fin n => !((legacyPrefixToData n ⟨c,x⟩) j).1) = prefixContextAddress c.val := by
  obtain ⟨c,hc⟩ := c
  subst n
  exact prefixContextAddress_unpack c x

/-- The stopped source angle-cell readout selects exactly the original
terminal address. This identifies the same actual mark in both charts. -/
theorem parentFrame_prefixCellReadout_address (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1))
    (x : Coordinates (c.val.plug .nil)) :
    (parentFrame h (prefixCellReadout h c x)).address = prefixContextAddress c.val := by
  rw [parentFrame_address]
  exact prefixContextAddress_legacyCell c x


private theorem rootPayloadAtCrop_none (u : AngleTree) :
    blackPayloadAt (crop u) [] = none := by
  cases u <;> rfl

/-- An actual finite crop retaining the chosen black address forces all
the original earliest-edge tests and the closed cut at that precise
selected port. A cut earlier on that path would hide the address. -/
theorem earliest_cut_of_actual_black_payload (h : ℕ) (p : PrefixData (h+1)) (u : AngleTree)
    (hp : blackPayloadAt (crop (graftPrefix (h+1) p u)) (parentFrame h p).address = some u) :
    NoEarlierCut h p ∧ continuationType (p (Fin.last h)) ≤ Real.pi/2 ∧ incomingNonobtuse u := by
  classical
  induction h with
  | zero =>
    have hBranch : blackPayloadAt
        (if cutAt (continuationType (p 0)) u then .blackLeaf u else crop u) [] = some u := by
      rw [parentFrame_zero,extendFrame_address,graftPrefix_succ] at hp
      cases hb : (p 0).1 <;>
        simp only [hb,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,
          graftPrefix_zero,spineAngles,BlackContext.address] at hp <;> exact hp
    have hCut : cutAt (continuationType (p 0)) u := by
      by_contra h
      rw [ite_eq_right h,rootPayloadAtCrop_none] at hBranch
      cases hBranch
    exact ⟨by intro j hj; omega,hCut.1,hCut.2⟩
  | succ h ih =>
    let tail : PrefixData (h+1) := fun j => p j.succ
    let v := graftPrefix (h+1) tail u
    let a := (parentFrame h tail).address
    have hBranch : blackPayloadAt
        (if cutAt (continuationType (p 0)) v then .blackLeaf v else crop v) a = some u := by
      rw [parentFrame_succ,extendFrame_address,graftPrefix_succ] at hp
      cases hb : (p 0).1 <;>
        simp only [hb,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,spineAngles] at hp <;>
        exact hp
    have hNo : ¬ cutAt (continuationType (p 0)) v := by
      intro hCut
      rw [ite_eq_left hCut] at hBranch
      have hLen : a.length = h+1 := by
        change (parentFrame h tail).address.length = h+1
        rw [parentFrame_address,List.length_ofFn]
      cases he : a with
      | nil => simp only [he,List.length_nil] at hLen; omega
      | cons b path =>
        rw [he] at hBranch
        cases hBranch
    rw [ite_eq_right hNo] at hBranch
    obtain ⟨hEarlier,hLast,hIn⟩ := ih tail hBranch
    refine ⟨?_,hLast,hIn⟩
    intro j hj
    cases j with
    | zero =>
      intro h
      exact hNo ⟨h.1,(graft_incoming _ _ _).mpr h.2⟩
    | succ j =>
      exact hEarlier j (by omega)


private theorem decodeContext_plug_nil (c : WP.V5.BC.PrefixContext Unit)
    (x : Coordinates (c.plug .nil)) :
    (WP.V5.BC.decodeContext c x).plug .nil = WP.V5.BC.decode (c.plug .nil) x := by
  induction c with
  | hole => rfl
  | left u t c ih =>
    cases u
    let q := WP.V5.BC.splitBranch (c.plug .nil) t x
    change BinaryTree.node q.1 ((WP.V5.BC.decodeContext c q.2.1).plug .nil)
      (WP.V5.BC.decode t q.2.2) = WP.V5.BC.decode (.node () (c.plug .nil) t) x
    rw [ih,WP.V5.BC.decode_branch]
  | right u t c ih =>
    cases u
    let q := WP.V5.BC.splitBranch t (c.plug .nil) x
    change BinaryTree.node q.1 (WP.V5.BC.decode t q.2.1)
      ((WP.V5.BC.decodeContext c q.2.2).plug .nil) = WP.V5.BC.decode (.node () t (c.plug .nil)) x
    rw [ih,WP.V5.BC.decode_branch]

private theorem graftLegacyPrefixCell_eq_decode {n : ℕ} (c : WP.V5.BC.PrefixIndex n)
    (x : Coordinates (c.val.plug .nil)) :
    graftPrefix n (legacyPrefixToData n ⟨c,x⟩) .nil = decode (c.val.plug .nil) x := by
  obtain ⟨c,hc⟩ := c
  subst n
  change graftPrefix c.depth (unpackPrefix c x) .nil = decode (c.plug .nil) x
  rw [graftPrefix_unpack, native_decode_legacy,decodeContext_plug_nil]

/-- A real black terminal address in the grafted angle tree is a genuine
first-cut source cell. The proof reads the same complete stored angles. -/
theorem halfStoppedPrefixCell_of_black_payload (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1))
    (x : Coordinates (c.val.plug .nil))
    (hAdmissible : WP.V5.BC.Admissible halfType.val (c.val.plug .nil) x)
    (hp : blackPayloadAt (crop (decode (c.val.plug .nil) x)) (prefixContextAddress c.val) = some .nil) :
    x ∈ halfStoppedPrefixCell h c := by
  let p := prefixCellReadout h c x
  have hGraft : graftPrefix (h+1) p .nil = decode (c.val.plug .nil) x :=
    graftLegacyPrefixCell_eq_decode c x
  have hPath : (parentFrame h p).address = prefixContextAddress c.val :=
    parentFrame_prefixCellReadout_address h c x
  obtain ⟨hEarly,hLast,_⟩ := earliest_cut_of_actual_black_payload h p .nil (by rwa [hGraft,hPath])
  exact ⟨hAdmissible,hLast,hEarly⟩


/-- The first-cut frame is exactly the original crop on the full
reconstructed angle tree of this stopped source cell. -/
theorem halfStoppedPrefixCell_crop_eq_frame (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1))
    (x : Coordinates (c.val.plug .nil)) (hx : x ∈ halfStoppedPrefixCell h c) :
    crop (decode (c.val.plug .nil) x) = (parentFrame h (prefixCellReadout h c x)).fill .nil := by
  have he : graftPrefix (h+1) (prefixCellReadout h c x) .nil = decode (c.val.plug .nil) x :=
    graftLegacyPrefixCell_eq_decode c x
  rw [← he]
  exact crop_stopped_parentFrame_nil h (prefixCellReadout h c x) hx.2.2 hx.2.1

end WP.V5.Brownian.BC.OrdinaryOffspring
