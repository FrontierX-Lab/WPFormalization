import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialStripCrossings

/-! The actual order of the two crossed ideal sides in the original
normalized cuff frame follows from their literal physical heights. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.EuclideanConvexFan

/-- Ordered finite boundary coordinates have their original
counterclockwise cyclic orientation in the Klein chart. -/
theorem actual_origin_finite_axial_triangle_orientation {x b c : ℝ}
    (hxb : x < b) (hbc : b < c) :
    0 < orient (finiteKleinIdeal x) (finiteKleinIdeal b) (finiteKleinIdeal c) := by
  have he : orient (finiteKleinIdeal x) (finiteKleinIdeal b) (finiteKleinIdeal c) =
      4*(b-x)*(c-b)*(c-x)/((1+x^2)*(1+b^2)*(1+c^2)) := by
    simp only [finiteKleinIdeal,orient,cross,Complex.sub_re,Complex.sub_im]
    have hx : 1+x^2 ≠ 0 := by positivity
    have hb : 1+b^2 ≠ 0 := by positivity
    have hc : 1+c^2 ≠ 0 := by positivity
    field_simp [hx,hb,hc]
    ring
  rw [he]
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hxb))
    (sub_pos.mpr hbc)) (sub_pos.mpr (hxb.trans hbc))) (by positivity)

/-- If only the first ideal endpoint is negative, the actual axis meets
the first directed side before the third directed side. -/
theorem actual_origin_fn_one_negative_axis_entry_exit
    {x b c : ℝ} (hx : x < 0) (hb : 0 < b) (hbc : b < c) :
    let r := actualOriginAxisCrossingParameter x b
    let s := actualOriginAxisCrossingParameter x c
    r < s ∧
      klein (axis r) ∈ openSegment ℝ (finiteKleinIdeal x) (finiteKleinIdeal b) ∧
      klein (axis s) ∈ openSegment ℝ (finiteKleinIdeal c) (finiteKleinIdeal x) := by
  intro r s
  have hc := hb.trans hbc
  refine ⟨?_,actual_origin_axis_crossing_parameter_mem_open_chord hx hb,?_⟩
  · have hP : 0 < -(x*b) := neg_pos.mpr (mul_neg_of_neg_of_pos hx hb)
    have hQ : -(x*b) < -(x*c) := neg_lt_neg (mul_lt_mul_of_neg_left hbc hx)
    exact Real.log_lt_log (Real.sqrt_pos.mpr hP) (Real.sqrt_lt_sqrt hP.le hQ)
  · rw [openSegment_symm]
    exact actual_origin_axis_crossing_parameter_mem_open_chord hx hc

/-- If the first two ideal endpoints are negative, the actual axis meets
the second directed side before the third directed side. -/
theorem actual_origin_fn_two_negative_axis_entry_exit
    {x b c : ℝ} (hxb : x < b) (hb : b < 0) (hc : 0 < c) :
    let r := actualOriginAxisCrossingParameter b c
    let s := actualOriginAxisCrossingParameter x c
    r < s ∧
      klein (axis r) ∈ openSegment ℝ (finiteKleinIdeal b) (finiteKleinIdeal c) ∧
      klein (axis s) ∈ openSegment ℝ (finiteKleinIdeal c) (finiteKleinIdeal x) := by
  intro r s
  have hx := hxb.trans hb
  refine ⟨?_,actual_origin_axis_crossing_parameter_mem_open_chord hb hc,?_⟩
  · have hP : 0 < -(b*c) := neg_pos.mpr (mul_neg_of_neg_of_pos hb hc)
    have hQ : -(b*c) < -(x*c) := neg_lt_neg (mul_lt_mul_of_pos_right hxb hc)
    exact Real.log_lt_log (Real.sqrt_pos.mpr hP) (Real.sqrt_lt_sqrt hP.le hQ)
  · rw [openSegment_symm]
    exact actual_origin_axis_crossing_parameter_mem_open_chord hx hc

end WP.V5.Brownian.BC
