import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.Nonobtuse

/-! Actual finite cubic/leaf/geometric vertex correspondences for the
already literal angular successor. These are fixed algorithms, not chosen
geometry decoders. Global side adjacency/lambda-gauge compatibility is not
asserted merely from these carrier bijections. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def turnCubic (l r a : Shape) :
    CubicIndex (.node () l r) ⊕ CubicIndex a ≃ CubicIndex l ⊕ CubicIndex (.node () r a) where
  toFun := Sum.elim
    (Sum.elim (fun u => Sum.inr (Sum.inl u))
      (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inr (Sum.inl i)))))
    (fun i => Sum.inr (Sum.inr (Sum.inr i)))
  invFun := Sum.elim (fun i => Sum.inl (Sum.inr (Sum.inl i)))
    (Sum.elim (fun u => Sum.inl (Sum.inl u))
      (Sum.elim (fun i => Sum.inl (Sum.inr (Sum.inr i))) Sum.inr))
  left_inv := by intro i; rcases i with (_ | (_ | _)) | _ <;> rfl
  right_inv := by intro i; rcases i with _ | (_ | (_ | _)) <;> rfl

def swingCubicEquiv : (s : Shape) → (a : Shape) →
    CubicIndex s ⊕ CubicIndex a ≃ CubicIndex (swingLeft s a) :=
  BinaryTree.rec
    (fun a => {
      toFun := Sum.elim Empty.elim id
      invFun := Sum.inr
      left_inv := by
        intro i
        cases i with
        | inl i => exact Empty.elim i
        | inr i => rfl
      right_inv := fun _ => rfl})
    (fun _ l r L _ a => (turnCubic l r a).trans (L (.node () r a)))

def successorCubicEquiv (s : Shape) : CubicIndex s ≃ CubicIndex (successorShape s) :=
  ({toFun := Sum.inl
    invFun := Sum.elim id Empty.elim
    left_inv := fun _ => rfl
    right_inv := by
      intro i
      cases i with
      | inl i => rfl
      | inr i => exact Empty.elim i} :
      CubicIndex s ≃ CubicIndex s ⊕ CubicIndex .nil).trans (swingCubicEquiv s .nil)

def successorVertexIndexEquiv (s : Shape) : VertexIndex s ≃ VertexIndex (successorShape s) :=
  (vertexPartitionEquiv s).symm.trans
    ((Equiv.sumCongr (successorCubicEquiv s) (successorLeafEquiv s)).trans
      (vertexPartitionEquiv (successorShape s)))

def successorFiniteTree (t : FiniteTree) : FiniteTree :=
  ⟨successorShape t.1,successorCoordinates t.1 t.2⟩

def successorGeometricVertexEquiv (t : FiniteTree) :
    Vertex (.inl t) ≃ Vertex (.inl (successorFiniteTree t)) :=
  (vertexIndexEquiv t).symm.trans
    ((successorVertexIndexEquiv t.1).trans (vertexIndexEquiv (successorFiniteTree t)))

def leftSpineCubic : (s : Shape) → CubicIndex s → Bool :=
  BinaryTree.rec Empty.elim
    (fun _ _ _ L _ => Sum.elim (fun _ => true) (Sum.elim L (fun _ => false)))

def vertexOnReversedPath (s : Shape) (v : VertexIndex s) : Bool :=
  Sum.elim (leftSpineCubic s) (fun _ => false) ((vertexPartitionEquiv s).symm v)

/-- Old side1 is the new incoming side0 at each reversed-path cubic;
off-path cubic and folded-leaf side indices keep their literal orientation. -/
def successorPortEquiv (s : Shape) (v : VertexIndex s) : Equiv.Perm (Fin 3) :=
  if vertexOnReversedPath s v then (finRotate 3).symm else Equiv.refl _

end WP.V5.Brownian.BC.CyclicReroot
