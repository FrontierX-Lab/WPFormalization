import Papers.WP.Proof.Geometry.ProperMeasuredZero.Costs

/-! Integral zero gives actual arbitrarily large measured-ball isometries.
This does not assume a compatible family or a global reconstruction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.MeasuredGeometry.ProperZero
open Set MeasureTheory
open scoped NNReal

private theorem positive_ae_cofinal {p : ℝ → Prop}
    (hp : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), p r) (R : ℝ) :
    ∃ r : ℝ, R < r ∧ 0 < r ∧ p r := by
  have ht : (volume : Measure ℝ) (Ioi (max R 0)) ≠ 0 := by
    rw [Real.volume_Ioi]
    exact ENNReal.top_ne_zero
  have hsub : Ioi (max R 0) ⊆ Ioi (0 : ℝ) := by
    intro r hr
    exact lt_of_le_of_lt (le_max_right R 0) hr
  have hq : ∀ᵐ r : ℝ ∂volume.restrict (Ioi (max R 0)), p r :=
    ae_restrict_of_ae_restrict_of_subset hsub hp
  obtain ⟨r, hr, hp'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ht hq
  exact ⟨r, lt_of_le_of_lt (le_max_left R 0) hr,
    lt_of_le_of_lt (le_max_right R 0) hr, hp'⟩

 theorem measured_balls_cofinal_of_localGHP_zero (X Y : ProperPointedMeasured)
    (h : localGHP X Y = 0) (R : ℝ≥0) :
    ∃ r : ℝ≥0, R < r ∧ RootedMeasuredIsometry
      (closedBallSpace X.toPointedMeasured r) (closedBallSpace Y.toPointedMeasured r) := by
  obtain ⟨r, hr, _hpos, hi⟩ := positive_ae_cofinal
    ((localGHP_zero_iff_ae_ball_isometry X Y).mp h) R
  refine ⟨r.toNNReal, ?_, hi⟩
  change (R : ℝ) < (r.toNNReal : ℝ)
  exact hr.trans_le (Real.le_coe_toNNReal _)

 theorem support_balls_cofinal_of_localGP_zero (X Y : ProperPointedMeasured)
    (h : localGP X Y = 0) (R : ℝ≥0) :
    ∃ r : ℝ≥0, R < r ∧ RootedSupportIsometry
      (closedBallSpace X.toPointedMeasured r) (closedBallSpace Y.toPointedMeasured r) := by
  obtain ⟨r, hr, _hpos, hi⟩ := positive_ae_cofinal
    ((localGP_zero_iff_ae_ball_support_isometry X Y).mp h) R
  refine ⟨r.toNNReal, ?_, hi⟩
  change (R : ℝ) < (r.toNNReal : ℝ)
  exact hr.trans_le (Real.le_coe_toNNReal _)

end WP.V5.MeasuredGeometry.ProperZero
