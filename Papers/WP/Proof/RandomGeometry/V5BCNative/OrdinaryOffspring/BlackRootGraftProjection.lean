import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftStopped
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.MarkedBlackRootSideReadout

/-! Actual mark and finite-forest projection of the original stopped angular
cell. The comparison uses the original boundary address, not a chosen mark. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot hiding halfType
open Common ComponentPruning ComponentPatch TerminalPort TerminalPortIndex FirstRecordExact FixedCutProduct
open WP.V5.Brownian.BC.Geometry CyclicReroot

private def markedSeedAddress (d : BlackMutantRootSeed) : Option (List Bool) :=
  vertexAddress d.1.shape (embedLeaf d.1.shape d.2.2.val.val)

private theorem markedSeed_eq_of_angle_and_address (d e : BlackMutantRootSeed)
    (hAngle : forgetBlackMutant d = forgetBlackMutant e)
    (hAddr : markedSeedAddress d = markedSeedAddress e) : d = e := by
  rcases d with ⟨p,x,i⟩
  rcases e with ⟨q,y,j⟩
  change (⟨p,x⟩ : RootBlobSeed) = ⟨q,y⟩ at hAngle
  have hP : p = q := congrArg Sigma.fst hAngle
  subst q
  have hX : x = y := eq_of_heq (Sigma.mk.inj hAngle).2
  subst y
  have hMark : i = j := blackOffspringPort_address_injective p hAddr
  rw [hMark]

/-- A genuine non-red downward leaf is the corresponding actual
black offspring port of this native ordinary patch. -/
def blackPortAtLeaf (s : Shape) (red : Option (LeafNodeIndex s))
    (mark : LeafNodeIndex s) (hMark : red ≠ some mark) : BlackOffspringPort ⟨s,red.map Sum.inr⟩ :=
  ⟨⟨Sum.inr mark,by
      intro h
      cases red with
      | none => cases h
      | some i =>
        exact hMark (congrArg some (Sum.inr.inj (Option.some.inj h)))⟩,
    Sum.inr_ne_inl⟩

/-- The original geometry at an actual stopped cell determines its public
marked angular seed and all original other black descendant trees. -/
theorem actual_blackMutant_projection_of_stopped_graft (h : ℕ)
    (c : WP.V5.BC.PrefixIndex (h+1)) (y : Coordinates (c.val.plug .nil))
    (s : Shape) (x : Coordinates s) (red : Option (LeafNodeIndex s))
    (mark : LeafNodeIndex s) (hMark : red ≠ some mark)
    (children : LeafNodeIndex s → AngleTree)
    (hy : y ∈ halfStoppedPrefixCell h c)
    (hAddress : prefixContextAddress c.val = nodeAddress s (embedLeafNode s mark))
    (hCrop : crop (decode (c.val.plug .nil) y) = fillPatchLeaves s x red children) :
    let q : CutRecord := recordMk h (prefixCellReadout h c y)
    blackMutantAtFirstCut q = ⟨⟨s,red.map Sum.inr⟩,x,blackPortAtLeaf s red mark hMark⟩ ∧
    ∀ j, red ≠ some j → j ≠ mark →
      blackSiblingAtFirstCut q (nodeAddress s (embedLeafNode s j)) = some (children j) := by
  intro q
  let p := prefixCellReadout h c y
  let frame := parentFrame h p
  have hFrame : frame.fill .nil = fillPatchLeaves s x red children :=
    (halfStoppedPrefixCell_crop_eq_frame h c y hy).symm.trans hCrop
  have hMarkAddress : frame.address = nodeAddress s (embedLeafNode s mark) :=
    (parentFrame_prefixCellReadout_address h c y).trans hAddress
  constructor
  · apply markedSeed_eq_of_angle_and_address
    · change candidateSeed (frame.fill .nil) false = (⟨⟨s,red.map Sum.inr⟩,x⟩ : RootBlobSeed)
      rw [hFrame]
      exact congrArg (seedOfCropData false) (cropData_fillPatchLeaves s x red children)
    · change markedSeedAddress (blackMutantAtFirstCut q) =
        some (nodeAddress s (embedLeafNode s mark))
      have ha : markedSeedAddress (blackMutantAtFirstCut q) = some frame.address :=
        blackMutantAtFirstCut_address q
      exact ha.trans (congrArg some hMarkAddress)
  · intro j hRed hNe
    have hPath : nodeAddress s (embedLeafNode s j) ≠ frame.address := by
      rw [hMarkAddress]
      exact fun he => hNe (blackPatch_embedLeafNode_injective _ (nodeAddress_injective _ he))
    unfold blackSiblingAtFirstCut
    change (if nodeAddress s (embedLeafNode s j) = frame.address then none else
      blackPayloadAt (frame.fill .nil) (nodeAddress s (embedLeafNode s j))) = _
    rw [ite_eq_right hPath,hFrame]
    exact blackPayloadAt_fillPatchLeaves s x red children j hRed


/-- Direct source realization of each literal marked ordinary black-root
cell under the original public first-cut projection, including every
side branch observable used by the branching law. -/
theorem exists_actual_blackMutant_projection_of_graft (s : Shape) (x : Coordinates s)
    (red : Option (LeafNodeIndex s)) (shape : LeafNodeIndex s → Shape)
    (z : ∀ j, Coordinates (shape j)) (mark : LeafNodeIndex s)
    (hMark : red ≠ some mark) (hNil : shape mark = .nil)
    (hRed : ∀ i, red = some i → shape i = .nil)
    (hCell : BlobPatchCell ⟨s,red.map Sum.inr⟩ x)
    (hSide : ∀ i, StrictAdmissible (graftLeafIncoming halfType.val s x i) (shape i) (z i))
    (hHalf : ∀ i, red ≠ some i → incomingNonobtuse (decode (shape i) (z i))) :
    ∃ (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1)) (y : Coordinates (c.val.plug .nil)),
      y ∈ halfStoppedPrefixCell h c ∧
      let q : CutRecord := recordMk h (prefixCellReadout h c y)
      blackMutantAtFirstCut q = ⟨⟨s,red.map Sum.inr⟩,x,blackPortAtLeaf s red mark hMark⟩ ∧
      ∀ j, red ≠ some j → j ≠ mark →
        blackSiblingAtFirstCut q (nodeAddress s (embedLeafNode s j)) = some (decode (shape j) (z j)) := by
  obtain ⟨h,c,y,hy,ha,hCrop⟩ :=
    exists_actual_stopped_prefix_of_marked_black_graft s x red shape z mark hMark hNil hRed hCell hSide hHalf
  exact ⟨h,c,y,hy,actual_blackMutant_projection_of_stopped_graft h c y s x red mark hMark _ hy ha hCrop⟩

/-- The marked angular root and all actual finite side trees can be read
directly from the retained angular patch and the grafted native descendants. -/
def ordinaryBlackGraftReadout (s : Shape) (x : Coordinates s)
    (red : Option (LeafNodeIndex s)) (mark : LeafNodeIndex s) (hMark : red ≠ some mark)
    (children : LeafNodeIndex s → AngleTree) :
    BlackMutantRootSeed × (List Bool → Option AngleTree) :=
  (⟨⟨s,red.map Sum.inr⟩, x, blackPortAtLeaf s red mark hMark⟩,
    fun path => if path = nodeAddress s (embedLeafNode s mark) then none
      else blackPayloadAt (fillPatchLeaves s x red children) path)

/-- The actual stopped first-cut readout is the direct graft readout
at every address, including those that are not black leaf addresses. -/
theorem actual_blackMutant_and_allSide_projection_of_stopped_graft (h : ℕ)
    (c : WP.V5.BC.PrefixIndex (h+1)) (y : Coordinates (c.val.plug .nil))
    (s : Shape) (x : Coordinates s) (red : Option (LeafNodeIndex s))
    (mark : LeafNodeIndex s) (hMark : red ≠ some mark)
    (children : LeafNodeIndex s → AngleTree)
    (hy : y ∈ halfStoppedPrefixCell h c)
    (hAddress : prefixContextAddress c.val = nodeAddress s (embedLeafNode s mark))
    (hCrop : crop (decode (c.val.plug .nil) y) = fillPatchLeaves s x red children) :
    let q : CutRecord := recordMk h (prefixCellReadout h c y)
    (blackMutantAtFirstCut q, blackSiblingAtFirstCut q) =
      ordinaryBlackGraftReadout s x red mark hMark children := by
  intro q
  have hm := actual_blackMutant_projection_of_stopped_graft h c y s x red mark hMark children
    hy hAddress hCrop
  apply Prod.ext hm.1
  funext path
  let frame := parentFrame h (prefixCellReadout h c y)
  have hFrame : frame.fill .nil = fillPatchLeaves s x red children :=
    (halfStoppedPrefixCell_crop_eq_frame h c y hy).symm.trans hCrop
  have hMarked : frame.address = nodeAddress s (embedLeafNode s mark) :=
    (parentFrame_prefixCellReadout_address h c y).trans hAddress
  change (if path = frame.address then none else blackPayloadAt (frame.fill .nil) path) =
    (if path = nodeAddress s (embedLeafNode s mark) then none
      else blackPayloadAt (fillPatchLeaves s x red children) path)
  rw [hFrame,hMarked]

end WP.V5.Brownian.BC.OrdinaryOffspring
