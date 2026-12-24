import Papers.WP.Proof.Geometry.ProperMeasuredZero.Relations
import Papers.WP.Proof.Geometry.ProperMeasuredZero.Costs

/-! Actual rooted measured isometries restrict to ambient closed balls.
No inward approximability, length-space property or null-sphere premise is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.MeasuredGeometry.ProperZero
open Set Metric MeasureTheory
open scoped NNReal

 theorem measured_closedBall {X Y : PointedMeasured}
    (h : RootedMeasuredIsometry X Y) (r : ℝ≥0) :
    RootedMeasuredIsometry (closedBallSpace X r) (closedBallSpace Y r) := by
  obtain ⟨e, he, hm⟩ := h
  have hp : ∀ x : X, x ∈ closedBall X.root (r : ℝ) ↔ e x ∈ closedBall Y.root (r : ℝ) := by
    intro x
    rw [← he]
    simp only [mem_closedBall, e.dist_eq]
  let er : closedBall X.root (r : ℝ) ≃ᵢ closedBall Y.root (r : ℝ) :=
    { toEquiv := e.toEquiv.subtypeEquiv hp
      isometry_toFun := fun _ _ => e.edist_eq _ _ }
  refine ⟨er, ?_, ?_⟩
  · apply Subtype.ext
    exact he
  · change (X.measure.comap (Subtype.val : closedBall X.root (r : ℝ) → X)).map
        (er : closedBall X.root (r : ℝ) → closedBall Y.root (r : ℝ)) =
      Y.measure.comap (Subtype.val : closedBall Y.root (r : ℝ) → Y)
    apply (MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet).map_injective
    rw [Measure.map_map measurable_subtype_coe er.continuous.measurable]
    have hcomp : (Subtype.val : closedBall Y.root (r : ℝ) → Y) ∘ er =
        e ∘ (Subtype.val : closedBall X.root (r : ℝ) → X) := rfl
    rw [hcomp, ← Measure.map_map e.continuous.measurable measurable_subtype_coe]
    change (X.measure.comap (Subtype.val : closedBall X.root (r : ℝ) → X) |>.map Subtype.val).map e =
      (Y.measure.comap (Subtype.val : closedBall Y.root (r : ℝ) → Y)).map Subtype.val
    rw [map_comap_subtype_coe isClosed_closedBall.measurableSet,
      map_comap_subtype_coe isClosed_closedBall.measurableSet]
    have hpre : e ⁻¹' closedBall Y.root (r : ℝ) = closedBall X.root (r : ℝ) := by
      rw [e.preimage_closedBall, ← he, e.symm_apply_apply]
    rw [← hpre, ← Measure.restrict_map e.continuous.measurable isClosed_closedBall.measurableSet, hm]

 theorem localGHP_zero_of_measured_isometry (X Y : ProperPointedMeasured)
    (h : RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) : localGHP X Y = 0 := by
  apply (localGHP_zero_iff_ae_ball_isometry X Y).mpr
  exact Filter.Eventually.of_forall fun r => measured_closedBall h r.toNNReal

/-- Whole-carrier measure-preserving isometries leave the literal local cost
invariant. Only the proved triangle and the forward zero implication occur. -/
 theorem localGHP_invariant (X X' Y Y' : ProperPointedMeasured)
    (hX : RootedMeasuredIsometry X.toPointedMeasured X'.toPointedMeasured)
    (hY : RootedMeasuredIsometry Y.toPointedMeasured Y'.toPointedMeasured) :
    localGHP X Y = localGHP X' Y' := by
  have hx := localGHP_zero_of_measured_isometry X X' hX
  have hy := localGHP_zero_of_measured_isometry Y Y' hY
  have hx' : localGHP X' X = 0 := by rw [localGHP_symm, hx]
  have hy' : localGHP Y' Y = 0 := by rw [localGHP_symm, hy]
  apply le_antisymm
  · calc
      localGHP X Y ≤ localGHP X X' + localGHP X' Y := localGHP_triangle _ _ _
      _ ≤ localGHP X X' + (localGHP X' Y' + localGHP Y' Y) :=
        add_le_add le_rfl (localGHP_triangle _ _ _)
      _ = _ := by rw [hx, hy']; ring
  · calc
      localGHP X' Y' ≤ localGHP X' X + localGHP X Y' := localGHP_triangle _ _ _
      _ ≤ localGHP X' X + (localGHP X Y + localGHP Y Y') :=
        add_le_add le_rfl (localGHP_triangle _ _ _)
      _ = _ := by rw [hx', hy]; ring

 theorem properGHP_representative_inf_eq (X Y : ProperPointedMeasured) :
    localGHPDistance (toProperGHP X) (toProperGHP Y) = localGHP X Y := by
  exact RepresentativeInfimum.representative_inf_eq
    (fun A B : ProperPointedMeasured => RootedMeasuredIsometry A.toPointedMeasured B.toPointedMeasured)
    localGHP proper_measured_relation_equivalence localGHP_invariant X Y

end WP.V5.MeasuredGeometry.ProperZero
