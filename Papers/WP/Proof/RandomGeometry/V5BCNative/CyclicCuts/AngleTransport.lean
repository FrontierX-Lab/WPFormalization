import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.AnglesAtVertices
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.PackedCoordinates

/-! The literal global angle map and cubic-vertex correspondence commute.
Only the reversed left path receives the fixed local cyclic rotation. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem turnBranch_apply (l r a : Shape) (x : Coordinates (.node () l r)) (y : Coordinates a) :
    turnBranch l r a (x,y) = (leftCoordinates l r x,
      (WP.V5.BC.splitBranch r a).symm
        (rotateAngles (firstAngles l r x),rightCoordinates l r x,y)) := by
  change ((WP.V5.BC.splitBranch l r x).2.1,
    (WP.V5.BC.splitBranch r a).symm
      (rotateAngles (WP.V5.BC.splitBranch l r x).1,(WP.V5.BC.splitBranch l r x).2.2,y)) = _
  rw [WP.V5.BC.splitBranch_apply]
  rfl

def carriedCubicAngle (s a : Shape) (x : Coordinates s) (y : Coordinates a) :
    CubicIndex s ⊕ CubicIndex a → ℝ × ℝ :=
  Sum.elim (fun i => if leftSpineCubic s i then rotateAngles (cubicAngles s x i) else cubicAngles s x i)
    (fun i => cubicAngles a y i)

theorem swing_cubicAngles (s : Shape) : ∀ (a : Shape) (x : Coordinates s) (y : Coordinates a)
    (i : CubicIndex s ⊕ CubicIndex a),
    cubicAngles (swingLeft s a) (swingCoordinates s a (x,y)) (swingCubicEquiv s a i) =
      carriedCubicAngle s a x y i := by
  induction s with
  | nil =>
    intro a x y i
    cases i with
    | inl i => exact Empty.elim i
    | inr i => rfl
  | node u l r hl hr =>
    cases u
    intro a x y i
    change cubicAngles (swingLeft l (.node () r a))
      (swingCoordinates l (.node () r a) (turnBranch l r a (x,y)))
      (swingCubicEquiv l (.node () r a) (turnCubic l r a i)) = _
    rw [turnBranch_apply,hl]
    rcases i with (_ | (i | i)) | i
    · change firstAngles r a ((WP.V5.BC.splitBranch r a).symm
        (rotateAngles (firstAngles l r x),rightCoordinates l r x,y)) = rotateAngles (firstAngles l r x)
      exact packed_first r a _ _ _
    · rfl
    · change cubicAngles r
        (leftCoordinates r a ((WP.V5.BC.splitBranch r a).symm
          (rotateAngles (firstAngles l r x),rightCoordinates l r x,y))) i =
            cubicAngles r (rightCoordinates l r x) i
      rw [packed_left]
    · change cubicAngles a
        (rightCoordinates r a ((WP.V5.BC.splitBranch r a).symm
          (rotateAngles (firstAngles l r x),rightCoordinates l r x,y))) i = cubicAngles a y i
      rw [packed_right]

theorem successor_cubicAngles (s : Shape) (x : Coordinates s) (i : CubicIndex s) :
    cubicAngles (successorShape s) (successorCoordinates s x) (successorCubicEquiv s i) =
      if leftSpineCubic s i then rotateAngles (cubicAngles s x i) else cubicAngles s x i :=
  swing_cubicAngles s .nil x WP.V5.BC.emptyCoordinates (Sum.inl i)

theorem strict_cubicAngles_positive (s : Shape) : ∀ (θ : ℝ) (x : Coordinates s),
    StrictAdmissible θ s x → ∀ i : CubicIndex s, cubicAngles s x i ∈ positiveAngleTriangle := by
  induction s with
  | nil => intro θ x h i; exact Empty.elim i
  | node u l r hl hr =>
    cases u
    intro θ x h i
    rcases h with ⟨hθ0,hθπ,ha,hb,hθsum,hsum,hL,hR⟩
    rcases i with _ | (i | i)
    · exact ⟨ha,hb,hsum⟩
    · exact hl _ _ hL i
    · exact hr _ _ hR i

end WP.V5.Brownian.BC.CyclicReroot
