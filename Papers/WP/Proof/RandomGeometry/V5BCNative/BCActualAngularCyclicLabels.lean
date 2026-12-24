import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualAngularCutLabelReversal
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicBoundaryOrder.Coherence

/-! All physical leaf-label differences survive the literal cyclic angular reroot. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.CyclicReroot

open Common HeadBlob VertexRoot
open WP.V5.Brownian.BC.Geometry

/-- The signed path increment from the incoming edge to the given original leaf. -/
def angularLeafNodeLabel : (s : Shape) → Coordinates s → LeafNodeIndex s → ℝ
  | .nil, _, _ => 0
  | .node () l r, x, .inl i =>
    let ab := firstAngles l r x
    leftLabelIncrement ab.1 ab.2 + angularLeafNodeLabel l (leftCoordinates l r x) i
  | .node () l r, x, .inr i =>
    let ab := firstAngles l r x
    rightLabelIncrement ab.1 ab.2 + angularLeafNodeLabel r (rightCoordinates l r x) i

/-- All boundary ports carry the angular trace with the incoming gauge set to zero. -/
def angularLeafLabel (s : Shape) (x : Coordinates s) : LeafIndex s → ℝ :=
  Sum.elim (fun _ => 0) (angularLeafNodeLabel s x)

/-- The leaf recursion is exactly the finite physical trace already used in the contour. -/
theorem traceFrom_angularLeafNodeLabel (s : Shape) (x : Coordinates s)
    (i : LeafNodeIndex s) (c : Code) (L : ℝ) :
    traceFrom c (.finite (decode s x), L) (nodeAddress s (embedLeafNode s i)) =
      some (.finite .nil, L + angularLeafNodeLabel s x i) := by
  induction s generalizing L with
  | nil =>
    change some (TraceState.finite .nil,L) = some (.finite .nil,L + 0)
    rw [add_zero]
  | node u l r hl hr =>
    cases u
    let ab := firstAngles l r x
    rcases i with i | i
    · change traceFrom c (.finite (decode l (leftCoordinates l r x)),
        L + leftLabelIncrement ab.1 ab.2) (nodeAddress l (embedLeafNode l i)) =
        some (.finite .nil,L + (leftLabelIncrement ab.1 ab.2 +
          angularLeafNodeLabel l (leftCoordinates l r x) i))
      rw [hl, add_assoc]
    · change traceFrom c (.finite (decode r (rightCoordinates l r x)),
        L + rightLabelIncrement ab.1 ab.2) (nodeAddress r (embedLeafNode r i)) =
        some (.finite .nil,L + (rightLabelIncrement ab.1 ab.2 +
          angularLeafNodeLabel r (rightCoordinates l r x) i))
      rw [hr, add_assoc]

private def leftmostLeaf : (s : Shape) → LeafNodeIndex s
  | .nil => ()
  | .node () l _ => .inl (leftmostLeaf l)

private theorem leftLabelIncrement_rotateAngles (ab : ℝ × ℝ)
    (ha : 0 < ab.1) (hb : 0 < ab.2) (hab : ab.1 + ab.2 < Real.pi) :
    leftLabelIncrement (rotateAngles ab).1 (rotateAngles ab).2 =
      rightLabelIncrement ab.1 ab.2 - leftLabelIncrement ab.1 ab.2 := by
  have hsum : ab.2 + (Real.pi - ab.1 - ab.2) = Real.pi - ab.1 := by ring
  have ha' : 0 < Real.sin ab.1 := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hb' : 0 < Real.sin ab.2 := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hsum' : 0 < Real.sin (ab.1 + ab.2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) hab
  change 2 * Real.log (Real.sin ab.2 / Real.sin (ab.2 + (Real.pi - ab.1 - ab.2))) = _
  rw [hsum, Real.sin_pi_sub]
  unfold rightLabelIncrement leftLabelIncrement
  rw [Real.log_div hb'.ne' ha'.ne', Real.log_div hb'.ne' hsum'.ne',
    Real.log_div ha'.ne' hsum'.ne']
  ring

private theorem swing_angularLeafLabel (s a : Shape) (x : Coordinates s) (y : Coordinates a)
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 a y)
    (hsplice : rootOpposite s x + rootOpposite a y < Real.pi)
    (i : LeafNodeIndex s ⊕ LeafNodeIndex a) :
    angularLeafLabel (swingLeft s a) (swingCoordinates s a (x,y)) (swingBoundaryEquiv s a i) =
      Sum.elim (angularLeafNodeLabel s x) (angularLeafNodeLabel a y) i -
        angularLeafNodeLabel s x (leftmostLeaf s) := by
  induction s generalizing a with
  | nil =>
    cases i with
    | inl i => change (0 : ℝ) = 0 - 0; rw [sub_zero]
    | inr i =>
      change angularLeafNodeLabel a y i = angularLeafNodeLabel a y i - 0
      rw [sub_zero]
  | node u l r hl hr =>
    cases u
    let ab := firstAngles l r x
    let y' := (WP.V5.BC.splitBranch r a).symm (rotateAngles ab,rightCoordinates l r x,y)
    change angularLeafLabel (swingLeft l (.node () r a))
      (swingCoordinates l (.node () r a) (turnBranch l r a (x,y)))
      (swingBoundaryEquiv l (.node () r a)
        (Equiv.sumAssoc (LeafNodeIndex l) (LeafNodeIndex r) (LeafNodeIndex a) i)) = _
    rw [turnBranch_apply]
    have hL : StrictAdmissible 0 l (leftCoordinates l r x) := strict_free l _ _ hx.2.2.2.2.2.2.1
    rw [hl (.node () r a) (leftCoordinates l r x) y' hL
      (turnBranch_free_accumulator l r a x y hx hy hsplice) (turnBranch_splice l r a x y hx)]
    rcases i with (i | i) | i
    · change angularLeafNodeLabel l (leftCoordinates l r x) i -
          angularLeafNodeLabel l (leftCoordinates l r x) (leftmostLeaf l) =
        (leftLabelIncrement ab.1 ab.2 + angularLeafNodeLabel l (leftCoordinates l r x) i) -
          (leftLabelIncrement ab.1 ab.2 +
            angularLeafNodeLabel l (leftCoordinates l r x) (leftmostLeaf l))
      ring
    · change (leftLabelIncrement (firstAngles r a y').1 (firstAngles r a y').2 +
          angularLeafNodeLabel r (leftCoordinates r a y') i) -
            angularLeafNodeLabel l (leftCoordinates l r x) (leftmostLeaf l) =
        (rightLabelIncrement ab.1 ab.2 + angularLeafNodeLabel r (rightCoordinates l r x) i) -
          (leftLabelIncrement ab.1 ab.2 +
            angularLeafNodeLabel l (leftCoordinates l r x) (leftmostLeaf l))
      dsimp only [y']
      rw [packed_first, packed_left, leftLabelIncrement_rotateAngles ab
        hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.2.1]
      ring
    · change (rightLabelIncrement (firstAngles r a y').1 (firstAngles r a y').2 +
          angularLeafNodeLabel a (rightCoordinates r a y') i) -
            angularLeafNodeLabel l (leftCoordinates l r x) (leftmostLeaf l) =
        angularLeafNodeLabel a y i - (leftLabelIncrement ab.1 ab.2 +
          angularLeafNodeLabel l (leftCoordinates l r x) (leftmostLeaf l))
      dsimp only [y']
      rw [packed_first, packed_right, FiniteForestCoding.rightLabelIncrement_rotateAngles]
      ring

private theorem successor_angularLeafLabel (s : Shape) (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) (i : LeafIndex s) :
    angularLeafLabel (successorShape s) (successorCoordinates s x) (successorLeafEquiv s i) =
      angularLeafLabel s x i - angularLeafNodeLabel s x (leftmostLeaf s) := by
  rw [← successorLeaf_recursive_eq_ordered]
  have hnil : StrictAdmissible 0 .nil WP.V5.BC.emptyCoordinates := ⟨le_rfl,Real.pi_pos⟩
  have hsplice : rootOpposite s x + rootOpposite .nil WP.V5.BC.emptyCoordinates < Real.pi := by
    simpa only [rootOpposite_nil, add_zero] using free_rootOpposite_lt_pi s x hx
  cases i with
  | inl i =>
    exact swing_angularLeafLabel s .nil x WP.V5.BC.emptyCoordinates hx hnil hsplice (Sum.inr i)
  | inr i =>
    exact swing_angularLeafLabel s .nil x WP.V5.BC.emptyCoordinates hx hnil hsplice (Sum.inl i)

/-- A rotation of the actual patch root subtracts the same base label at
every physical boundary port, including original and new root ports. -/
theorem successor_angularLeafLabel_difference (s : Shape) (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) (i j : LeafIndex s) :
    angularLeafLabel (successorShape s) (successorCoordinates s x) (successorLeafEquiv s j) -
      angularLeafLabel (successorShape s) (successorCoordinates s x) (successorLeafEquiv s i) =
      angularLeafLabel s x j - angularLeafLabel s x i := by
  rw [successor_angularLeafLabel s x hx j, successor_angularLeafLabel s x hx i]
  ring

end WP.V5.Brownian.BC.CyclicReroot
