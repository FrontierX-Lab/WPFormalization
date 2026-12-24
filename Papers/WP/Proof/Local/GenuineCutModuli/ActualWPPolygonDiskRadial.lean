import Mathlib.Tactic.Linarith
import Mathlib.Topology.UnitInterval
import Vendor.SurfaceClassification.LeanEval.ChallengeDeps

/-! The true benchmark complex disk radially deforms to its boundary. -/

noncomputable section

namespace WP.Topology.CanonicalOrientableEuler

open Set Metric

private theorem actualDiskRadial_norm
    (t : unitInterval) (z : Complex.ClosedUnitDisc) (hz : z.val ≠ 0) :
    ‖((1 - (t : ℝ)) + (t : ℝ) / ‖z.val‖) • z.val‖ =
      (1 - (t : ℝ)) * ‖z.val‖ + (t : ℝ) := by
  have h : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) / ‖z.val‖ :=
    add_nonneg (sub_nonneg.mpr t.property.2) (div_nonneg t.property.1 (norm_nonneg _))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h, add_mul,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

/-- The actual radial homotopy on the original closed disk. The marked center
is supplied as the outside value for the restriction to the punctured disk. -/
def actualPolygonDiskRadial (t : unitInterval) (z : Complex.ClosedUnitDisc) :
    Complex.ClosedUnitDisc :=
  if h : z.val = 0 then z else
    ⟨((1 - (t : ℝ)) + (t : ℝ) / ‖z.val‖) • z.val, by
      rw [mem_closedBall_zero_iff, actualDiskRadial_norm t z h]
      have hr : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
      have h := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr t.property.2)
      linarith only [h]⟩

theorem actualPolygonDiskRadial_boundary (t : unitInterval) (z : Complex.ClosedUnitDisc)
    (hz : ‖z.val‖ = 1) : actualPolygonDiskRadial t z = z := by
  have h0 : z.val ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    norm_num at hz
  rw [actualPolygonDiskRadial, dite_eq_right h0]
  apply Subtype.ext
  change ((1 - (t : ℝ)) + (t : ℝ) / ‖z.val‖) • z.val = z.val
  rw [hz, div_one, sub_add_cancel, one_smul]

theorem actualPolygonDiskRadial_at_zero (z : Complex.ClosedUnitDisc) :
    actualPolygonDiskRadial 0 z = z := by
  by_cases hz : z.val = 0
  · rw [actualPolygonDiskRadial, dite_eq_left hz]
  · rw [actualPolygonDiskRadial, dite_eq_right hz]
    apply Subtype.ext
    change ((1 - 0) + 0 / ‖z.val‖) • z.val = z.val
    simp

theorem actualPolygonDiskRadial_at_one_norm (z : Complex.ClosedUnitDisc)
    (hz : z.val ≠ 0) : ‖(actualPolygonDiskRadial 1 z).val‖ = 1 := by
  rw [actualPolygonDiskRadial, dite_eq_right hz]
  change ‖((1 - (1 : ℝ)) + 1 / ‖z.val‖) • z.val‖ = 1
  have h := actualDiskRadial_norm (1 : unitInterval) z hz
  change ‖((1 - (1 : ℝ)) + 1 / ‖z.val‖) • z.val‖ =
    (1 - (1 : ℝ)) * ‖z.val‖ + 1 at h
  simpa only [sub_self, zero_mul, zero_add] using h

theorem actualPolygonDiskRadial_nonzero (t : unitInterval) (z : Complex.ClosedUnitDisc)
    (hz : z.val ≠ 0) : (actualPolygonDiskRadial t z).val ≠ 0 := by
  rw [actualPolygonDiskRadial, dite_eq_right hz, ← norm_ne_zero_iff]
  change ‖((1 - (t : ℝ)) + (t : ℝ) / ‖z.val‖) • z.val‖ ≠ 0
  rw [actualDiskRadial_norm t z hz]
  by_cases ht : (t : ℝ) = 0
  · rw [ht, sub_zero, one_mul, add_zero]
    exact norm_ne_zero_iff.mpr hz
  · exact (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr t.property.2) (norm_nonneg _))
      (lt_of_le_of_ne t.property.1 (fun h0 => ht h0.symm))).ne'

end WP.Topology.CanonicalOrientableEuler
