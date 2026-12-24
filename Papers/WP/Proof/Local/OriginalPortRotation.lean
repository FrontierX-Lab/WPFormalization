import Papers.WP.Proof.Local.OriginalPortLabels

/-! A single elementary rotation shifts the labels on the entire glued tree by a constant. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.CyclicReroot
open Common HeadBlob VertexRoot FiniteForestCoding
open WP.V5.Brownian.BC.Geometry

theorem turn_gluedTrace (l r a : Shape) (x : Coordinates (.node () l r)) (y : Coordinates a)
    (hx : StrictAdmissible 0 (.node () l r) x)
    (v : NodeIndex (.node () l r) ⊕ NodeIndex a) (j : Fin 3) :
    let ab := firstAngles l r x
    let y' := (WP.V5.BC.splitBranch r a).symm (rotateAngles ab,rightCoordinates l r x,y)
    gluedTrace l (.node () r a) (leftCoordinates l r x) y'
      (turnNode l r a v) (turnNodePort l r a v j) =
      gluedTrace (.node () l r) a x y v j - leftLabelIncrement ab.1 ab.2 := by
  intro ab y'
  have h := physical_left_rotate ab hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.2.1
  rcases v with (u | (v | v)) | v
  · change localPortShift (firstAngles r a y') ((finRotate 3).symm j) =
      localPortShift ab j - _
    dsimp only [y']
    rw [packed_first]
    exact portShift_turn ab hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.2.1 j
  · change nodePortTrace l (leftCoordinates l r x) v j =
      leftLabelIncrement ab.1 ab.2 + nodePortTrace l (leftCoordinates l r x) v j - _
    ring
  · change leftLabelIncrement (firstAngles r a y').1 (firstAngles r a y').2 +
        nodePortTrace r (leftCoordinates r a y') v j =
      rightLabelIncrement ab.1 ab.2 + nodePortTrace r (rightCoordinates l r x) v j - _
    dsimp only [y']
    rw [packed_first,packed_left,h]
    ring
  · change rightLabelIncrement (firstAngles r a y').1 (firstAngles r a y').2 +
        nodePortTrace a (rightCoordinates r a y') v j =
      nodePortTrace a y v j - _
    dsimp only [y']
    rw [packed_first,packed_right,rightLabelIncrement_rotateAngles]
    ring

theorem swing_gluedTrace (s a : Shape) (x : Coordinates s) (y : Coordinates a)
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 a y)
    (hsplice : rootOpposite s x + rootOpposite a y < Real.pi) :
    ∃ c : ℝ, ∀ (v : NodeIndex s ⊕ NodeIndex a) (j : Fin 3),
      vertexPortTrace (swingLeft s a) (swingCoordinates s a (x,y))
        (swingNodeEquiv s a v) (gluedSourcePort s a v j) =
        gluedTrace s a x y v j - c := by
  induction s generalizing a with
  | nil =>
    refine ⟨0,fun v j => ?_⟩
    rw [sub_zero]
    cases v <;> rfl
  | node u l r hl hr =>
    cases u
    let ab := firstAngles l r x
    let y' := (WP.V5.BC.splitBranch r a).symm (rotateAngles ab,rightCoordinates l r x,y)
    have hL : StrictAdmissible 0 l (leftCoordinates l r x) := strict_free l _ _ hx.2.2.2.2.2.2.1
    obtain ⟨c,hc⟩ := hl (.node () r a) (leftCoordinates l r x) y' hL
      (turnBranch_free_accumulator l r a x y hx hy hsplice) (turnBranch_splice l r a x y hx)
    refine ⟨leftLabelIncrement ab.1 ab.2 + c,fun v j => ?_⟩
    rw [gluedSourcePort_turn]
    change vertexPortTrace (swingLeft l (.node () r a))
      (swingCoordinates l (.node () r a) (turnBranch l r a (x,y)))
      (swingNodeEquiv l (.node () r a) (turnNode l r a v))
      (gluedSourcePort l (.node () r a) (turnNode l r a v) (turnNodePort l r a v j)) = _
    rw [turnBranch_apply,hc,turn_gluedTrace l r a x y hx,sub_sub]

end WP.V5.Brownian.BC.CyclicReroot
