import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalTriangleCorners
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientSideGluing

/-! The two selected sides at one actual finite crossing have exactly
opposite original ideal endpoints. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

private theorem orient_eq_zero_of_open_chord (a b q : ℂ) (h : q ∈ openSegment ℝ a b) :
    orient a b q = 0 := by
  obtain ⟨r,s,_,_,hrs,he⟩ := h
  rw [←he,orient_combo a b a b r s hrs,orient_self_left,orient_self_right,
    mul_zero,mul_zero,add_zero]

private theorem orient_pos_of_next_open_chord (a b c q : ℂ) (h : 0 < orient a b c)
    (hq : q ∈ openSegment ℝ b c) : 0 < orient a b q := by
  obtain ⟨r,s,_,hs,hrs,he⟩ := hq
  rw [←he,orient_combo a b b c r s hrs,orient_self_right,mul_zero,zero_add]
  exact mul_pos hs h

private theorem identical_oriented_side_of_common_crossing (a b c x y z q : ℂ)
    (hA : 0 < orient a b c) (hB : 0 < orient x y z)
    (hHull : convexHull ℝ ({a,b,c} : Set ℂ) = convexHull ℝ ({x,y,z} : Set ℂ))
    (h₁ : q ∈ openSegment ℝ a b) (h₂ : q ∈ openSegment ℝ x y) : a = x ∧ b = y := by
  have hZ := orient_eq_zero_of_open_chord a b q h₁
  rcases actual_origin_equal_oriented_triangle_hulls_cyclic a b c x y z hA hB hHull with
    ⟨hx,hy,_⟩ | ⟨hx,hy,_⟩ | ⟨hx,hy,_⟩
  · exact ⟨hx.symm,hy.symm⟩
  · rw [hx,hy] at h₂
    exact ((ne_of_gt (orient_pos_of_next_open_chord a b c q hA h₂)) hZ).elim
  · rw [hx,hy] at h₂
    have hOri : 0 < orient c a b := by rwa [orient_cyclic c a b]
    have hPos := orient_pos_of_next_open_chord c a b q hOri h₁
    exact ((ne_of_gt hPos) (orient_eq_zero_of_open_chord c a q h₂)).elim

/-- If the actual adjacent crossed tiles are each given in their directed
crossing order, their first two ideal corners agree in reverse order. -/
theorem actual_origin_fn_crossed_lifted_sides_have_opposite_endpoints
    {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)
    (t u : ActualOriginLiftedFanCell S i) (hNe : t ≠ u)
    (a b c d e f q : ℂ) (hq : ‖q‖ < 1)
    (hO₁ : 0 < orient a b c) (hO₂ : 0 < orient d e f)
    (hT : actualOriginLiftedFanTriangle S i t = convexHull ℝ ({a,b,c} : Set ℂ))
    (hU : actualOriginLiftedFanTriangle S i u = convexHull ℝ ({d,e,f} : Set ℂ))
    (hQ₁ : q ∈ openSegment ℝ a b) (hQ₂ : q ∈ openSegment ℝ d e) : a = e ∧ b = d := by
  have hMem (x y z : ℂ) (h : q ∈ openSegment ℝ x y) : q ∈ convexHull ℝ ({x,y,z} : Set ℂ) := by
    apply convexHull_mono (show ({x,y} : Set ℂ) ⊆ {x,y,z} by
      rintro _ (rfl | rfl) <;> simp)
    rw [convexHull_pair]
    exact openSegment_subset_segment ℝ _ _ h
  obtain ⟨x,y,z,w,hO₃,hO₄,hSide,hX,hY⟩ := actual_origin_lifted_fan_contact_is_paired_side S i
    t u hNe q hq (hT.symm ▸ hMem a b c hQ₁) (hU.symm ▸ hMem d e f hQ₂)
  obtain ⟨hAX,hBY⟩ := identical_oriented_side_of_common_crossing a b c x y z q hO₁ hO₃
    (hT.symm.trans hX) hQ₁ hSide
  obtain ⟨hDY,hEX⟩ := identical_oriented_side_of_common_crossing d e f y x w q hO₂ hO₄
    (hU.symm.trans hY) hQ₂ (openSegment_symm ℝ x y ▸ hSide)
  exact ⟨hAX.trans hEX.symm,hBY.trans hDY.symm⟩

end WP.V5.Brownian.BC
