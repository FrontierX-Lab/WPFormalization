import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.OppositeAngle

/-! Own strict interior-cell compatibility of the literal structural and
angle-array reroot. The only splice hypothesis is the actual adjacent
opposite-angle inequality. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem turnBranch_free_accumulator (l r a : Shape) (x : Coordinates (.node () l r))
    (y : Coordinates a) (hx : StrictAdmissible 0 (.node () l r) x)
    (hy : StrictAdmissible 0 a y) (hsplice : rootOpposite (.node () l r) x + rootOpposite a y < Real.pi) :
    StrictAdmissible 0 (.node () r a)
      ((WP.V5.BC.splitBranch r a).symm
        (rotateAngles (firstAngles l r x),rightCoordinates l r x,y)) := by
  rcases hx with ⟨_,_,ha,hb,_,hab,hL,hR⟩
  have hacc : StrictAdmissible (Real.pi-(firstAngles l r x).1-(firstAngles l r x).2) a y := by
    apply (strict_root_iff a _ y).mpr
    exact ⟨by linarith,by linarith,hy,hsplice⟩
  simp only [StrictAdmissible,packed_first,packed_left,packed_right,rotateAngles]
  exact ⟨le_rfl,Real.pi_pos,hb,by linarith,by linarith,by linarith,hR,hacc⟩

theorem turnBranch_splice (l r a : Shape) (x : Coordinates (.node () l r))
    (y : Coordinates a) (hx : StrictAdmissible 0 (.node () l r) x) :
    rootOpposite l (leftCoordinates l r x) +
      rootOpposite (.node () r a)
        ((WP.V5.BC.splitBranch r a).symm
          (rotateAngles (firstAngles l r x),rightCoordinates l r x,y)) < Real.pi := by
  have hL := strict_root_sum l (firstAngles l r x).1 _ hx.2.2.2.2.2.2.1
  simp only [rootOpposite_node,packed_first,rotateAngles]
  linarith

theorem swingCoordinates_free (s : Shape) : ∀ (a : Shape) (x : Coordinates s) (y : Coordinates a),
    StrictAdmissible 0 s x → StrictAdmissible 0 a y →
    rootOpposite s x + rootOpposite a y < Real.pi →
    StrictAdmissible 0 (swingLeft s a) (swingCoordinates s a (x,y)) := by
  induction s with
  | nil => intro a x y hx hy hsp; exact hy
  | node u l r hl hr =>
    cases u
    intro a x y hx hy hsp
    change StrictAdmissible 0 (swingLeft l (.node () r a))
      (swingCoordinates l (.node () r a) (turnBranch l r a (x,y)))
    rw [turnBranch_apply]
    apply hl
    · exact strict_free l _ _ hx.2.2.2.2.2.2.1
    · exact turnBranch_free_accumulator l r a x y hx hy hsp
    · exact turnBranch_splice l r a x y hx

theorem successorCoordinates_free (s : Shape) (x : Coordinates s) (θ : ℝ)
    (h : StrictAdmissible θ s x) :
    StrictAdmissible 0 (successorShape s) (successorCoordinates s x) := by
  apply swingCoordinates_free s .nil x WP.V5.BC.emptyCoordinates
  · exact strict_free s θ x h
  · exact ⟨le_rfl,Real.pi_pos⟩
  · simpa only [rootOpposite_nil,add_zero] using
      free_rootOpposite_lt_pi s x (strict_free s θ x h)

end WP.V5.Brownian.BC.CyclicReroot
