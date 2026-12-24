import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNAxialCrossingOrder
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity

/-! A true cuff segment between two distinct ideal sides lies in the
genuine tile interior. Both possible sign orders use the same original
Klein and arclength readouts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane

namespace WP.V5.Brownian.BC

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicModel.FiniteCut

private theorem actual_origin_open_chord_to_open_chord_inside
    (a b c x y z : ℂ) (ho : 0 < orient a b c)
    (hx : x ∈ openSegment ℝ a b) (hy : y ∈ openSegment ℝ c a)
    (hz : z ∈ openSegment ℝ x y) :
    z ∈ interior (convexHull ℝ ({a,b,c} : Set ℂ)) := by
  obtain ⟨α,β,hα,hβ,hAB,hx⟩ := hx
  obtain ⟨μ,ν,hμ,hν,hMN,hy⟩ := hy
  obtain ⟨s,t,hs,ht,hST,hz⟩ := hz
  have hO₁ := (orient_cyclic a b c) ▸ ho
  have hO₂ := (orient_cyclic c a b).symm ▸ ho
  have h₁ : orient a b x = 0 := by rw [←hx,orient_combo _ _ _ _ _ _ hAB]; simp
  have h₂ : 0 < orient a b y := by
    rw [←hy,orient_combo _ _ _ _ _ _ hMN,orient_self_left,mul_zero,add_zero]
    exact mul_pos hμ ho
  have h₃ : 0 < orient b c x := by
    rw [←hx,orient_combo _ _ _ _ _ _ hAB,orient_self_left,mul_zero,add_zero]
    exact mul_pos hα hO₁
  have h₄ : 0 < orient b c y := by
    rw [←hy,orient_combo _ _ _ _ _ _ hMN,orient_self_right,mul_zero,zero_add]
    exact mul_pos hν hO₁
  have h₅ : 0 < orient c a x := by
    rw [←hx,orient_combo _ _ _ _ _ _ hAB,orient_self_right,mul_zero,zero_add]
    exact mul_pos hβ hO₂
  have h₆ : orient c a y = 0 := by rw [←hy,orient_combo _ _ _ _ _ _ hMN]; simp
  apply (ideal_triangle_interior_iff_chord_signs _ _ _ _ ho).mpr
  refine ⟨?_,?_,?_⟩
  · rw [←hz,orient_combo _ _ _ _ _ _ hST,h₁,mul_zero,zero_add]
    exact mul_pos ht h₂
  · rw [←hz,orient_combo _ _ _ _ _ _ hST]
    exact add_pos (mul_pos hs h₃) (mul_pos ht h₄)
  · rw [←hz,orient_combo _ _ _ _ _ _ hST,h₆,mul_zero,add_zero]
    exact mul_pos hs h₅

private theorem actual_origin_axial_between_mem_open_chord
    (a b z : ℝ) (hz : z ∈ Ioo a b) :
    klein (axis z) ∈ openSegment ℝ (klein (axis a)) (klein (axis b)) := by
  apply mem_openSegment_of_ne_left_right
  · intro h
    exact hz.1.ne (isometry_axis.injective (klein_injective h))
  · intro h
    exact hz.2.ne' (isometry_axis.injective (klein_injective h))
  apply metric_between_mem_klein_segment
  simp only [isometry_axis.dist_eq]
  rw [Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr hz.1),
    abs_of_neg (sub_neg.mpr hz.2),abs_of_neg (sub_neg.mpr (hz.1.trans hz.2))]
  ring

/-- The genuine interval between the two true crossed sides lies in
the original normalized tile interior when only its first pole is negative. -/
theorem actual_origin_fn_one_negative_axis_inside_between_crossings
    {x b c : ℝ} (hx : x < 0) (hb : 0 < b) (hbc : b < c) {w : ℝ}
    (hw : w ∈ Ioo (actualOriginAxisCrossingParameter x b) (actualOriginAxisCrossingParameter x c)) :
    klein (axis w) ∈ interior
      (convexHull ℝ ({finiteKleinIdeal x,finiteKleinIdeal b,finiteKleinIdeal c} : Set ℂ)) := by
  have he := actual_origin_fn_one_negative_axis_entry_exit hx hb hbc
  exact actual_origin_open_chord_to_open_chord_inside _ _ _ _ _ _
    (actual_origin_finite_axial_triangle_orientation (hx.trans hb) hbc) he.2.1 he.2.2
    (actual_origin_axial_between_mem_open_chord _ _ _ hw)

/-- The genuine interval between the two true crossed sides lies in
the original normalized tile interior when its first two poles are negative. -/
theorem actual_origin_fn_two_negative_axis_inside_between_crossings
    {x b c : ℝ} (hxb : x < b) (hb : b < 0) (hc : 0 < c) {w : ℝ}
    (hw : w ∈ Ioo (actualOriginAxisCrossingParameter b c) (actualOriginAxisCrossingParameter x c)) :
    klein (axis w) ∈ interior
      (convexHull ℝ ({finiteKleinIdeal x,finiteKleinIdeal b,finiteKleinIdeal c} : Set ℂ)) := by
  let a₀ := finiteKleinIdeal x
  let b₀ := finiteKleinIdeal b
  let c₀ := finiteKleinIdeal c
  have hRotate : ({c₀,a₀,b₀} : Set ℂ) = {a₀,b₀,c₀} := by
    ext y
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  rw [←hRotate]
  have he := actual_origin_fn_two_negative_axis_entry_exit hxb hb hc
  have ho := actual_origin_finite_axial_triangle_orientation hxb (hb.trans hc)
  apply actual_origin_open_chord_to_open_chord_inside c₀ a₀ b₀ _ _ (klein (axis w))
    ((orient_cyclic c₀ a₀ b₀).symm ▸ ho) he.2.2 he.2.1
  rw [openSegment_symm]
  exact actual_origin_axial_between_mem_open_chord _ _ _ hw

end WP.V5.Brownian.BC
