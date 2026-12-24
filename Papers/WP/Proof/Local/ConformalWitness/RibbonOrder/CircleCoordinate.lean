import Papers.WP.Proof.Local.ConformalWitness.RibbonOrder.ActualDarts

/-! A real coordinate on the ACTUAL punctured complex circle. This will
calibrate the original four labelled directions without assigning an
abstract cyclic order or extending an unspecified sphere map. -/

noncomputable section
open Set Topology
open scoped ComplexConjugate

namespace WP.V5.Local.ConformalWitness.RibbonOrder

abbrev PuncturedCircle := {z : Circle // z ≠ 1}

def circleCoord (z : PuncturedCircle) : ℝ :=
  (z.val : ℂ).im / (1 - (z.val : ℂ).re)

theorem circleCoord_den_pos (z : PuncturedCircle) : 0 < 1 - (z.val : ℂ).re := by
  have hre : (z.val : ℂ).re ≤ 1 := (Complex.re_le_norm _).trans_eq z.val.norm_coe
  have hn := Circle.normSq_coe z.val
  change (z.val : ℂ).re * (z.val : ℂ).re + (z.val : ℂ).im * (z.val : ℂ).im = 1 at hn
  by_contra h
  have he : (z.val : ℂ).re = 1 := by linarith
  have hi : (z.val : ℂ).im = 0 := by nlinarith [sq_nonneg (z.val : ℂ).im]
  apply z.property
  apply Circle.ext
  apply Complex.ext
  · simpa only [Circle.coe_one, Complex.one_re] using he
  · simpa only [Circle.coe_one, Complex.one_im] using hi

theorem point_den_ne_zero (t : ℝ) : (t : ℂ) - Complex.I ≠ 0 := by
  intro he
  have hh := congrArg Complex.im he
  norm_num at hh

/-- The rational inverse is an actual point of the original complex circle. -/
def circlePoint (t : ℝ) : Circle :=
  Circle.ofConjDivSelf ((t : ℂ) - Complex.I) (point_den_ne_zero t)

theorem circlePoint_re (t : ℝ) : (circlePoint t : ℂ).re = (t ^ 2 - 1) / (t ^ 2 + 1) := by
  simp [circlePoint, Circle.ofConjDivSelf, Complex.div_re, Complex.normSq_apply, pow_two]
  ring

theorem circlePoint_im (t : ℝ) : (circlePoint t : ℂ).im = 2 * t / (t ^ 2 + 1) := by
  simp [circlePoint, Circle.ofConjDivSelf, Complex.div_im, Complex.normSq_apply, pow_two, two_mul]
  ring

theorem circlePoint_ne_one (t : ℝ) : circlePoint t ≠ 1 := by
  intro he
  have hr := congrArg (fun z : Circle => (z : ℂ).re) he
  have hh : (t ^ 2 - 1) / (t ^ 2 + 1) = 1 := by
    simpa only [circlePoint_re, Circle.coe_one, Complex.one_re] using hr
  have hd : t ^ 2 + 1 ≠ 0 := by positivity
  have hmul := (div_eq_iff hd).mp hh
  nlinarith

def circleParameter (t : ℝ) : PuncturedCircle := ⟨circlePoint t, circlePoint_ne_one t⟩

theorem circleCoord_circleParameter (t : ℝ) : circleCoord (circleParameter t) = t := by
  change (circlePoint t : ℂ).im / (1 - (circlePoint t : ℂ).re) = t
  rw [circlePoint_im, circlePoint_re]
  have hd : t ^ 2 + 1 ≠ 0 := by positivity
  have hden : 1 - (t ^ 2 - 1) / (t ^ 2 + 1) = 2 / (t ^ 2 + 1) := by
    field_simp
    ring
  rw [hden]
  field_simp

theorem circleParameter_circleCoord (z : PuncturedCircle) : circleParameter (circleCoord z) = z := by
  have hn := Circle.normSq_coe z.val
  change (z.val : ℂ).re * (z.val : ℂ).re + (z.val : ℂ).im * (z.val : ℂ).im = 1 at hn
  have hd : 1 - (z.val : ℂ).re ≠ 0 := (circleCoord_den_pos z).ne'
  have hD : circleCoord z ^ 2 + 1 ≠ 0 := by positivity
  apply Subtype.ext
  apply Circle.ext
  apply Complex.ext
  · change (circlePoint (circleCoord z) : ℂ).re = (z.val : ℂ).re
    rw [circlePoint_re]
    apply (div_eq_iff hD).mpr
    dsimp only [circleCoord]
    field_simp [hd]
    nlinarith [congrArg (fun r : ℝ => r * (z.val : ℂ).re) hn]
  · change (circlePoint (circleCoord z) : ℂ).im = (z.val : ℂ).im
    rw [circlePoint_im]
    apply (div_eq_iff hD).mpr
    dsimp only [circleCoord]
    field_simp [hd]
    nlinarith [congrArg (fun r : ℝ => r * (z.val : ℂ).im) hn]

theorem continuous_circleCoord : Continuous circleCoord := by
  have hc : Continuous (fun z : PuncturedCircle => (z.val : ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (Complex.continuous_im.comp hc).div
    (continuous_const.sub (Complex.continuous_re.comp hc))
    (fun z => (circleCoord_den_pos z).ne')

theorem continuous_circlePoint : Continuous circlePoint := by
  apply Continuous.subtype_mk
  change Continuous (fun t : ℝ => conj ((t : ℂ) - Complex.I) / ((t : ℂ) - Complex.I))
  have hc : Continuous (fun t : ℝ => (t : ℂ) - Complex.I) :=
    Complex.continuous_ofReal.sub continuous_const
  exact (Complex.continuous_conj.comp hc).div hc point_den_ne_zero

theorem continuous_circleParameter : Continuous circleParameter :=
  continuous_circlePoint.subtype_mk _

/-- A genuine homeomorphism of the original circle minus one original point
with the real line; both inverse formulas were proved on actual points. -/
def circleCoordinateHomeomorph : PuncturedCircle ≃ₜ ℝ where
  toFun := circleCoord
  invFun := circleParameter
  left_inv := circleParameter_circleCoord
  right_inv := circleCoord_circleParameter
  continuous_toFun := continuous_circleCoord
  continuous_invFun := continuous_circleParameter

end WP.V5.Local.ConformalWitness.RibbonOrder
