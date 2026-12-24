import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadForest.ChildDefinitions
import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalPort.Patch

/-! The marked black slot is an index of the original full saved forest,
not a fresh child ordering. Its address is the original incidence address. -/
noncomputable section
namespace WP.V5.Brownian.BC.TerminalPortIndex
open Common WP.V5.Brownian.BC.Geometry VertexRoot ComponentPruning ComponentPatch
open TerminalStability TerminalPort HeadForest

def blackAddress : (c : CroppedTree) → BlackIndex c → List Bool :=
  CroppedTree.rec Empty.elim (fun _ _ => [])
    (fun _ _ _ L R => Sum.elim (fun i => false::L i) (fun i => true::R i))

theorem blackPayloadAt_blackAddress (c : CroppedTree) : ∀ j : BlackIndex c,
    blackPayloadAt c (blackAddress c j)=some (blackDescendant c j) := by
  induction c with
  | redLeaf => intro j; exact Empty.elim j
  | blackLeaf t => intro j; rfl
  | cubic ab l r hl hr =>
    intro j
    cases j with
    | inl j => exact hl j
    | inr j => exact hr j

theorem blackLeafNode_address (c : CroppedTree) : ∀ j : BlackIndex c,
    nodeAddress (skeletonCell c).1 (embedLeafNode (skeletonCell c).1 (blackLeafNode c j))=
      blackAddress c j := by
  induction c with
  | redLeaf => intro j; exact Empty.elim j
  | blackLeaf t => intro j; rfl
  | cubic ab l r hl hr =>
    intro j
    cases j with
    | inl j => exact congrArg (false::·) (hl j)
    | inr j => exact congrArg (true::·) (hr j)

def slotIndex : (b : BlackContext) → (T : AngleTree) → BlackIndex (b.fill T) :=
  BlackContext.rec (fun _ => ())
    (fun _ _ _ I T => Sum.inl (I T)) (fun _ _ _ I T => Sum.inr (I T))

theorem slotIndex_address (b : BlackContext) (T : AngleTree) :
    blackAddress (b.fill T) (slotIndex b T)=b.address := by
  induction b with
  | hole => rfl
  | left ab sibling rest ih => exact congrArg (false::·) ih
  | right ab sibling rest ih => exact congrArg (true::·) ih

theorem slotIndex_descendant (b : BlackContext) (T : AngleTree) :
    blackDescendant (b.fill T) (slotIndex b T)=T := by
  induction b with
  | hole => rfl
  | left ab sibling rest ih => exact ih
  | right ab sibling rest ih => exact ih

def indexEquiv : (b : BlackContext) → (u v : AngleTree) → BlackIndex (b.fill u) ≃ BlackIndex (b.fill v) :=
  BlackContext.rec (fun _ _ => Equiv.refl Unit)
    (fun _ sibling _ I u v => Equiv.sumCongr (I u v) (Equiv.refl (BlackIndex sibling)))
    (fun _ sibling _ I u v => Equiv.sumCongr (Equiv.refl (BlackIndex sibling)) (I u v))

theorem indexEquiv_slot (b : BlackContext) (u v : AngleTree) :
    indexEquiv b u v (slotIndex b u)=slotIndex b v := by
  induction b with
  | hole => rfl
  | left ab sibling rest ih => exact congrArg Sum.inl ih
  | right ab sibling rest ih => exact congrArg Sum.inr ih

theorem indexEquiv_address (b : BlackContext) (u v : AngleTree) : ∀ j,
    blackAddress (b.fill v) (indexEquiv b u v j)=blackAddress (b.fill u) j := by
  induction b with
  | hole => intro j; rfl
  | left ab sibling rest ih =>
    intro j
    cases j with
    | inl j => exact congrArg (false::·) (ih j)
    | inr j => rfl
  | right ab sibling rest ih =>
    intro j
    cases j with
    | inl j => rfl
    | inr j => exact congrArg (true::·) (ih j)

theorem indexEquiv_descendant_other (b : BlackContext) (u v : AngleTree) : ∀ j,
    j≠slotIndex b u → blackDescendant (b.fill v) (indexEquiv b u v j)=blackDescendant (b.fill u) j := by
  induction b with
  | hole =>
    intro j hj
    cases j
    exact False.elim (hj rfl)
  | left ab sibling rest ih =>
    intro j hj
    cases j with
    | inl j => exact ih j (fun h => hj (congrArg Sum.inl h))
    | inr j => rfl
  | right ab sibling rest ih =>
    intro j hj
    cases j with
    | inl j => rfl
    | inr j => exact ih j (fun h => hj (congrArg Sum.inr h))

end WP.V5.Brownian.BC.TerminalPortIndex
