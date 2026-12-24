import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualAngularLeafReroot
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourCyclicReroot

/-! The signed physical trace on all three incident edges of every cubic vertex. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.CyclicReroot
open Common HeadBlob VertexRoot FiniteForestCoding
open WP.V5.Brownian.BC.Geometry

def localPortShift (ab : ℝ × ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then 0 else if j = 1 then leftLabelIncrement ab.1 ab.2
    else rightLabelIncrement ab.1 ab.2

def nodePortTrace : (s : Shape) → Coordinates s → NodeIndex s → Fin 3 → ℝ
  | .nil, _, _, _ => 0
  | .node () l r, x, .inl _, j => localPortShift (firstAngles l r x) j
  | .node () l r, x, .inr (.inl v), j =>
    let ab := firstAngles l r x
    leftLabelIncrement ab.1 ab.2 + nodePortTrace l (leftCoordinates l r x) v j
  | .node () l r, x, .inr (.inr v), j =>
    let ab := firstAngles l r x
    rightLabelIncrement ab.1 ab.2 + nodePortTrace r (rightCoordinates l r x) v j

def vertexPortTrace (s : Shape) (x : Coordinates s) : VertexIndex s → Fin 3 → ℝ :=
  Sum.elim (fun _ _ => 0) (nodePortTrace s x)

def gluedTrace (s a : Shape) (x : Coordinates s) (y : Coordinates a) :
    NodeIndex s ⊕ NodeIndex a → Fin 3 → ℝ :=
  Sum.elim (nodePortTrace s x) (nodePortTrace a y)

theorem physical_left_rotate (ab : ℝ × ℝ)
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

theorem portShift_turn (ab : ℝ × ℝ) (ha : 0 < ab.1) (hb : 0 < ab.2)
    (hab : ab.1 + ab.2 < Real.pi) (j : Fin 3) :
    localPortShift (rotateAngles ab) ((finRotate 3).symm j) =
      localPortShift ab j - leftLabelIncrement ab.1 ab.2 := by
  fin_cases j
  · change rightLabelIncrement (rotateAngles ab).1 (rotateAngles ab).2 =
      0 - leftLabelIncrement ab.1 ab.2
    rw [rightLabelIncrement_rotateAngles,zero_sub]
  · change 0 = leftLabelIncrement ab.1 ab.2 - leftLabelIncrement ab.1 ab.2
    rw [sub_self]
  · exact physical_left_rotate ab ha hb hab

end WP.V5.Brownian.BC.CyclicReroot
