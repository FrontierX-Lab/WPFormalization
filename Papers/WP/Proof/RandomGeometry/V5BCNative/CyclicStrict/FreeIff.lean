import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.SwingAdmissibility

/-! Exact two-way strict interior compatibility. No inverse reroot decoder
or desired global cut-cell conclusion is supplied as a premise. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem turnBranch_glued_free_iff (l r a : Shape) (x : Coordinates (.node () l r)) (y : Coordinates a) :
    (StrictAdmissible 0 l (leftCoordinates l r x) ∧
      StrictAdmissible 0 (.node () r a)
        ((WP.V5.BC.splitBranch r a).symm
          (rotateAngles (firstAngles l r x),rightCoordinates l r x,y)) ∧
      rootOpposite l (leftCoordinates l r x) +
        rootOpposite (.node () r a)
          ((WP.V5.BC.splitBranch r a).symm
            (rotateAngles (firstAngles l r x),rightCoordinates l r x,y)) < Real.pi) ↔
      (StrictAdmissible 0 (.node () l r) x ∧ StrictAdmissible 0 a y ∧
        rootOpposite (.node () l r) x + rootOpposite a y < Real.pi) := by
  constructor
  · rintro ⟨hL,hacc,hsp⟩
    simp only [StrictAdmissible,packed_first,packed_left,packed_right,rotateAngles] at hacc
    rcases hacc with ⟨_,_,hb,hc,_,hbc,hR,hA⟩
    simp only [rootOpposite_node,packed_first,rotateAngles] at hsp
    have ha : 0 < (firstAngles l r x).1 := by linarith
    have hapi : (firstAngles l r x).1 < Real.pi := by linarith
    have hLA : StrictAdmissible (firstAngles l r x).1 l (leftCoordinates l r x) := by
      apply (strict_root_iff l _ _).mpr
      exact ⟨le_of_lt ha,hapi,hL,by linarith⟩
    refine ⟨⟨le_rfl,Real.pi_pos,ha,hb,by linarith,by linarith,hLA,hR⟩,
      strict_free a _ y hA,?_⟩
    exact strict_root_sum a _ y hA
  · rintro ⟨hx,hy,hsp⟩
    exact ⟨strict_free l _ _ hx.2.2.2.2.2.2.1,
      turnBranch_free_accumulator l r a x y hx hy hsp,turnBranch_splice l r a x y hx⟩

theorem swingCoordinates_free_iff (s : Shape) : ∀ (a : Shape) (x : Coordinates s) (y : Coordinates a),
    StrictAdmissible 0 (swingLeft s a) (swingCoordinates s a (x,y)) ↔
      StrictAdmissible 0 s x ∧ StrictAdmissible 0 a y ∧
        rootOpposite s x + rootOpposite a y < Real.pi := by
  induction s with
  | nil =>
    intro a x y
    constructor
    · intro h
      exact ⟨⟨le_rfl,Real.pi_pos⟩,h,by simpa only [rootOpposite_nil,zero_add] using (free_rootOpposite_lt_pi a y h)⟩
    · rintro ⟨_,h,_⟩
      exact h
  | node u l r hl hr =>
    cases u
    intro a x y
    change StrictAdmissible 0 (swingLeft l (.node () r a))
      (swingCoordinates l (.node () r a) (turnBranch l r a (x,y))) ↔ _
    rw [turnBranch_apply,hl]
    exact turnBranch_glued_free_iff l r a x y

theorem successorCoordinates_free_iff (s : Shape) (x : Coordinates s) :
    StrictAdmissible 0 (successorShape s) (successorCoordinates s x) ↔ StrictAdmissible 0 s x := by
  constructor
  · intro h
    exact ((swingCoordinates_free_iff s .nil x WP.V5.BC.emptyCoordinates).mp h).1
  · intro h
    exact successorCoordinates_free s x 0 h

end WP.V5.Brownian.BC.CyclicReroot
