import Papers.WP.Proof.Local.ConformalWitness.RoseCrossing.CircleCalibration
import Papers.WP.Proof.Local.ConformalWitness.RootSectors.FourSectors

/-! Whole plane-ray fibers of the actual radial calibration. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.RoseCrossing

open WP.V5.Local.ConformalWitness.RootSectors
open WP.V5.Local.ConformalWitness.RibbonOrder
open LeanEval.Topology.ClassificationOfSurfaces

/-- Identify the two existing normalized direction constructions by their
actual complex coordinates, not by replacing either definition. -/
theorem radialDirection_eq_unitDirection (z : ℂ) (hz : z ≠ 0) :
    Circle.direction z hz = unitDirection z hz := by
  apply Subtype.ext
  rw [Circle.coe_direction]
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).mpr
  simpa only [Complex.real_smul, mul_comm] using (unitDirection_graph z hz).symm

/-- Every whole original positive ray, including its vertex, is carried to
exactly the selected whole positive ray. -/
theorem radialPlane_positiveRay_iff (h : Circle ≃ₜ Circle) (p : Circle) (z : ℂ) :
    radialPlaneHomeomorph h z ∈ positiveRay (h p) ↔ z ∈ positiveRay p := by
  by_cases hz : z = 0
  · subst z
    rw [radialPlaneHomeomorph_zero]
    constructor <;> intro _ <;> exact ⟨0, le_rfl, by simp only [zero_smul]⟩
  have hn : radialPlaneHomeomorph h z ≠ 0 := Circle.radialMap_ne_zero h hz
  rw [mem_positiveRay_iff _ _ hn, mem_positiveRay_iff _ _ hz,
    ← radialDirection_eq_unitDirection _ hn, ← radialDirection_eq_unitDirection _ hz]
  change Circle.direction (Circle.radialMap h z) hn = h p ↔ Circle.direction z hz = p
  rw [Circle.direction_radialMap]
  exact h.injective.eq_iff

/-- The true unit circle meets the horizontal coordinate axis in1 and-1. -/
theorem circle_im_eq_zero_iff (p : Circle) :
    (p : ℂ).im = 0 ↔ p = 1 ∨ p = -1 := by
  constructor
  · intro h
    have hn := Circle.normSq_coe p
    have hs : (p : ℂ).re ^ 2 = (1 : ℝ) ^ 2 := by
      simpa only [Complex.normSq_apply, h, mul_zero, add_zero, pow_two, one_mul] using hn
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hs with hr | hr
    · left
      apply Subtype.ext
      exact Complex.ext (by simpa only [Circle.coe_one, Complex.one_re] using hr)
        (by simpa only [Circle.coe_one, Complex.one_im] using h)
    · right
      apply Subtype.ext
      exact Complex.ext (by simpa using hr) (by simpa using h)
  · rintro (rfl | rfl) <;> simp

/-- Literal cardinal-direction values of the already constructed circle chart. -/
theorem circlePoint_zero_coe : (circlePoint 0 : ℂ) = -1 := by
  apply Complex.ext <;> norm_num [circlePoint_re, circlePoint_im]

theorem circlePoint_one_coe : (circlePoint 1 : ℂ) = Complex.I := by
  apply Complex.ext <;> norm_num [circlePoint_re, circlePoint_im]

theorem circlePoint_neg_one_coe : (circlePoint (-1) : ℂ) = -Complex.I := by
  apply Complex.ext <;> norm_num [circlePoint_re, circlePoint_im]

/-- Genuine coordinate-axis characterization of the horizontal two-ray set. -/
theorem mem_horizontal_rays_iff (z : ℂ) :
    z ∈ positiveRay (1 : Circle) ∪ positiveRay (-1 : Circle) ↔ z.im = 0 := by
  by_cases hz : z = 0
  · subst z
    exact iff_of_true (Or.inl ⟨0, le_rfl, by simp⟩) rfl
  rw [mem_union, mem_positiveRay_iff _ _ hz, mem_positiveRay_iff _ _ hz,
    ← circle_im_eq_zero_iff]
  have hg := unitDirection_graph z hz
  constructor
  · intro h
    have hh := congrArg Complex.im hg
    simpa only [Complex.smul_im, smul_eq_mul, h, mul_zero] using hh.symm
  · intro h
    have hh := congrArg Complex.im hg
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    simpa only [Complex.smul_im, smul_eq_mul, h, mul_eq_zero, hn, false_or] using hh

/-- The true unit circle meets the vertical axis in the two actual calibrated
finite points, with their signs fixed by the original coordinate formula. -/
theorem circle_re_eq_zero_iff (p : Circle) :
    (p : ℂ).re = 0 ↔ p = circlePoint (-1) ∨ p = circlePoint 1 := by
  constructor
  · intro h
    have hn := Circle.normSq_coe p
    have hs : (p : ℂ).im ^ 2 = (1 : ℝ) ^ 2 := by
      simpa only [Complex.normSq_apply, h, zero_mul, zero_add, pow_two, one_mul] using hn
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hs with hr | hr
    · right
      apply Subtype.ext
      rw [circlePoint_one_coe]
      exact Complex.ext (by simpa using h) (by simpa using hr)
    · left
      apply Subtype.ext
      rw [circlePoint_neg_one_coe]
      exact Complex.ext (by simpa using h) (by simpa using hr)
  · rintro (rfl | rfl) <;> simp only [circlePoint_re] <;> norm_num

theorem mem_vertical_rays_iff (z : ℂ) :
    z ∈ positiveRay (circlePoint (-1)) ∪ positiveRay (circlePoint 1) ↔ z.re = 0 := by
  by_cases hz : z = 0
  · subst z
    exact iff_of_true (Or.inl ⟨0, le_rfl, by simp⟩) rfl
  rw [mem_union, mem_positiveRay_iff _ _ hz, mem_positiveRay_iff _ _ hz,
    ← circle_re_eq_zero_iff]
  have hg := unitDirection_graph z hz
  constructor
  · intro h
    have hh := congrArg Complex.re hg
    simpa only [Complex.smul_re, smul_eq_mul, h, mul_zero] using hh.symm
  · intro h
    have hh := congrArg Complex.re hg
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    simpa only [Complex.smul_re, smul_eq_mul, h, mul_eq_zero, hn, false_or] using hh

/-- Whole first/middle ray pair becomes precisely the horizontal axis. -/
theorem calibrated_horizontal_iff (p : Circle) (a b c : PuncturedAt p)
    (hab : poleCoordinateHomeomorph p a < poleCoordinateHomeomorph p b)
    (hbc : poleCoordinateHomeomorph p b < poleCoordinateHomeomorph p c) (z : ℂ) :
    z ∈ positiveRay p ∪ positiveRay b.val ↔
      (radialPlaneHomeomorph (calibrateCircle p a b c hab hbc) z).im = 0 := by
  let h := calibrateCircle p a b c hab hbc
  have hp : h p = 1 := calibrateCircle_pole p a b c hab hbc
  have hb : h b.val = -1 := (calibrateCircle_middle p a b c hab hbc).trans
    (Subtype.ext circlePoint_zero_coe)
  rw [← mem_horizontal_rays_iff, ← hb, ← hp, mem_union, mem_union,
    radialPlane_positiveRay_iff, radialPlane_positiveRay_iff]

/-- Whole two remaining actual rays become precisely the vertical axis. -/
theorem calibrated_vertical_iff (p : Circle) (a b c : PuncturedAt p)
    (hab : poleCoordinateHomeomorph p a < poleCoordinateHomeomorph p b)
    (hbc : poleCoordinateHomeomorph p b < poleCoordinateHomeomorph p c) (z : ℂ) :
    z ∈ positiveRay a.val ∪ positiveRay c.val ↔
      (radialPlaneHomeomorph (calibrateCircle p a b c hab hbc) z).re = 0 := by
  let h := calibrateCircle p a b c hab hbc
  have ha : h a.val = circlePoint (-1) := calibrateCircle_first p a b c hab hbc
  have hc : h c.val = circlePoint 1 := calibrateCircle_last p a b c hab hbc
  rw [← mem_vertical_rays_iff, ← ha, ← hc, mem_union, mem_union,
    radialPlane_positiveRay_iff, radialPlane_positiveRay_iff]

end WP.V5.Local.ConformalWitness.RoseCrossing
