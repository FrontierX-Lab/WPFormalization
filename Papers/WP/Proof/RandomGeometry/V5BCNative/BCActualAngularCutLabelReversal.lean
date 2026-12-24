import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRerootedUpperContourSplice

/-! A cut at an actual cubic vertex reverses the signed trace on the old root path. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common CyclicReroot HeadBlob VertexRoot ActualParentTree BoundaryPayload
open WP.V5.Brownian.BC.Geometry

/-- Turning towards the left child, then crossing the old incoming edge
from that child, cancels the original oriented increment. -/
theorem rightLabelIncrement_rotateAngles (ab : ℝ × ℝ) :
    rightLabelIncrement (rotateAngles ab).1 (rotateAngles ab).2 =
      -leftLabelIncrement ab.1 ab.2 := by
  have h₁ : Real.pi - ab.1 - ab.2 = Real.pi - (ab.1 + ab.2) := by ring
  have h₂ : ab.2 + (Real.pi - ab.1 - ab.2) = Real.pi - ab.1 := by ring
  change 2 * Real.log (Real.sin (Real.pi - ab.1 - ab.2) /
    Real.sin (ab.2 + (Real.pi - ab.1 - ab.2))) = _
  rw [h₂,h₁,Real.sin_pi_sub,Real.sin_pi_sub,← inv_div,Real.log_inv]
  unfold leftLabelIncrement
  ring

/-- The same reversal on the right branch uses two rotations of the triangle. -/
theorem leftLabelIncrement_rotateAngles_twice (ab : ℝ × ℝ) :
    leftLabelIncrement (rotateAngles (rotateAngles ab)).1 (rotateAngles (rotateAngles ab)).2 =
      -rightLabelIncrement ab.1 ab.2 := by
  have h₁ : Real.pi - ab.1 - ab.2 = Real.pi - (ab.1 + ab.2) := by ring
  have h₂ : Real.pi - ab.2 - (Real.pi - ab.1 - ab.2) = ab.1 := by ring
  have h₃ : Real.pi - ab.1 - ab.2 + ab.1 = Real.pi - ab.2 := by ring
  change 2 * Real.log (Real.sin (Real.pi - ab.1 - ab.2) /
    Real.sin ((Real.pi - ab.1 - ab.2) + (Real.pi - ab.2 - (Real.pi - ab.1 - ab.2)))) = _
  rw [h₂,h₃,h₁,Real.sin_pi_sub,Real.sin_pi_sub,← inv_div,Real.log_inv]
  unfold rightLabelIncrement
  ring

private theorem traceFrom_append_of_some (c : Code) (z z' : TraceState × ℝ)
    (p q : List Bool) (h : traceFrom c z p = some z') :
    traceFrom c z (p ++ q) = traceFrom c z' q := by
  simp only [traceFrom, List.foldl_append] at h ⊢
  rw [h]

/-- In the original cut coordinates, the old incoming tree lies at the literal
reversed, complemented address. Its returned label is the initial label of
the new trace minus the signed increment on the original downward address. -/
theorem nodeCutCoordinates_reverse_signedTrace (s a : Shape) (v : NodeIndex s)
    (x : Coordinates s) (y : Coordinates a) (c : Code) (L L' R : ℝ) (z : TraceState)
    (h : traceFrom c (.finite (decode s x), L) (nodeAddress s v) = some (z, L')) :
    traceFrom c (.finite (decode (nodeCutShapes s a v).2 (nodeCutCoordinates s a v (x,y)).2),R)
        ((nodeAddress s v).reverse.map Bool.not) =
      some (.finite (decode a y),R + L - L') := by
  induction s generalizing a L L' R z with
  | nil =>
    cases v
    have hL : L = L' := congrArg Prod.snd (Option.some.inj h)
    change some (TraceState.finite (decode a y),R) = some (.finite (decode a y),R + L - L')
    rw [hL, add_sub_cancel_right]
  | node u l r hl hr =>
    cases u
    rcases v with _ | (v | v)
    · have hL : L = L' := congrArg Prod.snd (Option.some.inj h)
      change some (TraceState.finite (decode a y),R) = some (.finite (decode a y),R + L - L')
      rw [hL, add_sub_cancel_right]
    · let ab := firstAngles l r x
      let y' := (WP.V5.BC.splitBranch r a).symm (rotateAngles ab,rightCoordinates l r x,y)
      have hLeft : traceFrom c (.finite (decode l (leftCoordinates l r x)),
          L + leftLabelIncrement ab.1 ab.2) (nodeAddress l v) = some (z,L') := h
      have hRev := hl (.node () r a) v (leftCoordinates l r x) y'
        (L + leftLabelIncrement ab.1 ab.2) L' R z hLeft
      have hy' : decode (.node () r a) y' = .node (rotateAngles ab)
          (decode r (rightCoordinates l r x)) (decode a y) := by
        dsimp only [y', decode]
        rw [packed_first, packed_left, packed_right]
      rw [hy'] at hRev
      change traceFrom c
          (.finite (decode _ (nodeCutCoordinates l (.node () r a) v (turnBranch l r a (x,y))).2),R)
          ((false :: nodeAddress l v).reverse.map Bool.not) = _
      rw [turnBranch_apply]
      simp only [List.reverse_cons, List.map_append, List.map_cons, Bool.not_false, List.map_nil]
      rw [traceFrom_append_of_some c _ _ _ _ hRev]
      change some (TraceState.finite (decode a y),
        R + (L + leftLabelIncrement ab.1 ab.2) - L' +
          rightLabelIncrement (rotateAngles ab).1 (rotateAngles ab).2) = _
      rw [rightLabelIncrement_rotateAngles]
      congr 2
      ring
    · let ab := firstAngles l r x
      let y' := (WP.V5.BC.splitBranch a l).symm
        (rotateAngles (rotateAngles ab),y,leftCoordinates l r x)
      have hRight : traceFrom c (.finite (decode r (rightCoordinates l r x)),
          L + rightLabelIncrement ab.1 ab.2) (nodeAddress r v) = some (z,L') := h
      have hRev := hr (.node () a l) v (rightCoordinates l r x) y'
        (L + rightLabelIncrement ab.1 ab.2) L' R z hRight
      have hy' : decode (.node () a l) y' = .node (rotateAngles (rotateAngles ab))
          (decode a y) (decode l (leftCoordinates l r x)) := by
        dsimp only [y', decode]
        rw [packed_first, packed_left, packed_right]
      rw [hy'] at hRev
      change traceFrom c
          (.finite (decode _ (nodeCutCoordinates r (.node () a l) v
            (turnBranch r a l ((turnBranch l r a (x,y)).swap))).2),R)
          ((true :: nodeAddress r v).reverse.map Bool.not) = _
      have he : turnBranch r a l ((turnBranch l r a (x,y)).swap) =
          (rightCoordinates l r x,y') := by
        rw [turnBranch_apply]
        change turnBranch r a l (((WP.V5.BC.splitBranch r a).symm
          (rotateAngles ab,rightCoordinates l r x,y)),leftCoordinates l r x) = _
        rw [turnBranch_apply, packed_left, packed_first, packed_right]
      rw [he]
      simp only [List.reverse_cons, List.map_append, List.map_cons, Bool.not_true, List.map_nil]
      rw [traceFrom_append_of_some c _ _ _ _ hRev]
      change some (TraceState.finite (decode a y),
        R + (L + rightLabelIncrement ab.1 ab.2) - L' +
          leftLabelIncrement (rotateAngles (rotateAngles ab)).1
            (rotateAngles (rotateAngles ab)).2) = _
      rw [leftLabelIncrement_rotateAngles_twice]
      congr 2
      ring

end WP.V5.Brownian.BC.FiniteForestCoding
