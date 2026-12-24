import Papers.WP.Proof.Local.ConformalWitness.SideTransitions.CornerOverlaps

/-! Exact signed coordinates on the SAME actual circle. These formulas
calibrate local side indices; no cyclic-order or orientation tag is assumed. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.SectorIndices

open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.RibbonOrder

/-- Actual unit-circle inverse coordinates, with the original pole restored. -/
theorem pole_inverse_point (p : Circle) (u : ℝ) :
    ((poleCoordinateHomeomorph p).symm u).val = p * circlePoint u := by
  let q := (poleCoordinateHomeomorph p).symm u
  have hu : circleCoord (rotateToNorth p q) = u := (poleCoordinateHomeomorph p).apply_symm_apply u
  have h := congrArg Subtype.val (circleParameter_circleCoord (rotateToNorth p q))
  rw [hu] at h
  have he : p⁻¹ * q.val = circlePoint u := h.symm
  have hm := congrArg (fun z : Circle => p * z) he
  simpa only [mul_inv_cancel_left] using hm

theorem circlePoint_cross (c u : ℝ) :
    complexCross (circlePoint c : ℂ) (circlePoint u : ℂ) =
      2 * (c - u) * (1 + c * u) / ((c ^ 2 + 1) * (u ^ 2 + 1)) := by
  have hc : c ^ 2 + 1 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg c])
  have hu : u ^ 2 + 1 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg u])
  simp only [complexCross, circlePoint_re, circlePoint_im]
  field_simp
  ring

/-- Full actual cross formula for the SAME arbitrary-pole circle points. -/
theorem pole_inverse_cross (p : Circle) (c u : ℝ) :
    complexCross (((poleCoordinateHomeomorph p).symm c).val : ℂ)
      (((poleCoordinateHomeomorph p).symm u).val : ℂ) =
      2 * (c - u) * (1 + c * u) / ((c ^ 2 + 1) * (u ^ 2 + 1)) := by
  rw [pole_inverse_point, pole_inverse_point, Circle.coe_mul, Circle.coe_mul,
    complexCross_mul, Circle.normSq_coe, one_mul, circlePoint_cross]

/-- Locally positive1+c*u gives the literal signed order test. -/
theorem pole_inverse_cross_sign (p : Circle) (c u : ℝ) (hcu : 0 < 1 + c * u) :
    (0 < complexCross (((poleCoordinateHomeomorph p).symm c).val : ℂ)
      (((poleCoordinateHomeomorph p).symm u).val : ℂ) ↔ u < c) ∧
    (complexCross (((poleCoordinateHomeomorph p).symm c).val : ℂ)
      (((poleCoordinateHomeomorph p).symm u).val : ℂ) < 0 ↔ c < u) := by
  have hden : 0 < (c ^ 2 + 1) * (u ^ 2 + 1) :=
    mul_pos (by nlinarith [sq_nonneg c]) (by nlinarith [sq_nonneg u])
  have hfac : 0 < 2 * (1 + c * u) := mul_pos (by norm_num) hcu
  have he : 2 * (c - u) * (1 + c * u) = (2 * (1 + c * u)) * (c - u) := by ring
  rw [pole_inverse_cross, he]
  constructor
  · rw [lt_div_iff₀ hden, zero_mul, mul_pos_iff_of_pos_left hfac, sub_pos]
  · rw [div_lt_iff₀ hden, zero_mul]
    constructor
    · intro hn
      by_contra hu
      exact not_le_of_gt hn (mul_nonneg hfac.le (sub_nonneg.mpr (le_of_not_gt hu)))
    · intro hu
      exact mul_neg_of_pos_of_neg hfac (sub_neg.mpr hu)

/-- The original pole's cross is exactly positive denominator times the
actual coordinate, including its true sign on either unbounded interval. -/
theorem pole_cross_coordinate (p : Circle) (w : PuncturedAt p) :
    complexCross (p : ℂ) (w.val : ℂ) =
      (1 - ((rotateToNorth p w).val : ℂ).re) * poleCoordinateHomeomorph p w := by
  have hp : ((p⁻¹ : Circle) : ℂ) * (p : ℂ) = 1 := by
    rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  have h := complexCross_mul ((p⁻¹ : Circle) : ℂ) (p : ℂ) (w.val : ℂ)
  rw [hp, Circle.normSq_coe, one_mul] at h
  have h1 (z : ℂ) : complexCross 1 z = z.im := by simp [complexCross]
  rw [h1] at h
  rw [← h, poleCoordinate_formula]
  change (((p⁻¹ * w.val : Circle) : ℂ).im) =
    (1 - ((p⁻¹ * w.val : Circle) : ℂ).re) *
      (((p⁻¹ * w.val : Circle) : ℂ).im / (1 - ((p⁻¹ * w.val : Circle) : ℂ).re))
  have hd : 1 - ((p⁻¹ * w.val : Circle) : ℂ).re ≠ 0 :=
    (circleCoord_den_pos (rotateToNorth p w)).ne'
  field_simp [hd]

end WP.V5.Local.ConformalWitness.SectorIndices
