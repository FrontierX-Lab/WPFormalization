import Papers.WP.Proof.Geometry.CuspOpeningPhysicalClip
import Papers.WP.Proof.Geometry.CuspOpeningOldCuspStrip

/-! The closed overlap with the removed funnel in O.2 is on the actual
high unit plateau, including its curved rib endpoint. This is the
pointwise seam needed for closed tile pasting. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicModel

/-- The two closed geodesic inequalities give the complete retained
wedge, including the zero rail, curved rib and the clipped axis. -/
theorem closed_opening_wedge_eq_physical_axis_clip {d : ℝ} (hd : 0 < d)
    (hDR : d * openingAxisRadius d ≤ 1/4) :
    (fun z : ℍ => (z.re,z.im)) ⁻¹' openingClosedRetainedWedge d =
      {z : ℍ | z.re ≤ 0 ∧ 0 ≤ d*(z.re^2+z.im^2)+z.re ∧
        (z.re-1/2)^2+z.im^2 ≤ openingAxisRadius d^2} := by
  ext z
  let R := openingAxisRadius d
  have hR : 0 < R := openingAxisRadius_pos hd
  have hAxis (h : (z.re-1/2)^2+z.im^2 ≤ R^2) :
      0 < 2*d*z.re + 1 ∧ z.im ≤ R := by
    have hy : z.im ≤ R :=
      (sq_le_sq₀ z.im_pos.le hR.le).mp (by nlinarith only [h,sq_nonneg (z.re-1/2)])
    have hx : |z.re-1/2| ≤ R := (sq_le_sq₀ (abs_nonneg _) hR.le).mp (by
      rw [sq_abs]
      nlinarith only [h,sq_nonneg z.im])
    have hl : 1/2-R ≤ z.re := by linarith only [(abs_le.mp hx).1]
    exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left hl hd.le,hDR,hd],hy⟩
  have hRib (h : (z.re-1/2)^2+z.im^2 ≤ R^2) :
      -wedgeWidth d z.im ≤ z.re ↔ 0 ≤ d*(z.re^2+z.im^2)+z.re := by
    obtain ⟨hPos,hY⟩ := hAxis h
    have hDy : d*z.im ≤ 1/4 := (mul_le_mul_of_nonneg_left hY hd.le).trans hDR
    have hRad : 0 ≤ 1-4*d^2*z.im^2 := (by norm_num : (0:ℝ)≤3/4).trans
      (radicand_bounds hd z.im_pos.le hDy).1
    calc
      _ ↔ Real.sqrt (1-4*d^2*z.im^2) ≤ 2*d*z.re+1 := by
        rw [wedgeWidth,←neg_div,div_le_iff₀ (by positivity : 0 < 2*d)]
        constructor <;> intro h <;> nlinarith only [h]
      _ ↔ (Real.sqrt (1-4*d^2*z.im^2))^2 ≤ (2*d*z.re+1)^2 :=
        (sq_le_sq₀ (Real.sqrt_nonneg _) hPos.le).symm
      _ ↔ 0 ≤ (2*d*z.re+1)^2-(1-4*d^2*z.im^2) := by
        rw [Real.sq_sqrt hRad]
        exact sub_nonneg.symm
      _ ↔ _ := by
        rw [show (2*d*z.re+1)^2-(1-4*d^2*z.im^2) =
          4*d*(d*(z.re^2+z.im^2)+z.re) by ring]
        exact mul_nonneg_iff_of_pos_left (by positivity)
  constructor
  · intro hz
    exact ⟨hz.2.1.2,(hRib hz.2.2).mp hz.2.1.1,hz.2.2⟩
  · rintro ⟨hx,hRib',ha⟩
    exact ⟨⟨z.im_pos.le,(hAxis ha).2⟩,⟨(hRib ha).mpr hRib',hx⟩,ha⟩

/-- The normalized changed tile meets the physical waist only between
its two true ribs. The clipped-axis height bound therefore applies also
where the closed funnel tile touches the old tile or the added wedge. -/
theorem opening_closed_leaf_boundary_height {d : ℝ} (hd : 0 < d) (z : ℍ)
    (hRight : z.re ≤ 1) (hLeft : 0 ≤ d*(z.re^2+z.im^2)+z.re)
    (hAx : (z.re-1/2)^2+z.im^2 = openingAxisRadius d^2) :
    openingRibHeight d ≤ z.im := by
  have hAxis := (openingMatrix_axis_iff hd z).mpr hAx
  apply opening_axis_segment_above_rib hd z hAxis
  refine ⟨?_,hRight⟩
  have hEq : d*(z.re^2+z.im^2) + z.re = (1+d)*z.re + 1 := by
    rw [openingAxisRadius_sq hd] at hAx
    have hCancel : d * (1/d) = 1 := by field_simp
    linear_combination d*hAx + hCancel
  rw [hEq] at hLeft
  exact (div_le_iff₀ (by positivity : 0 < 1+d)).mpr (by linarith only [hLeft])

/-- The prescribed O.2 function equals the constant funnel value on
the entire overlap with the clipped physical axis. The old cutoff
plateau is used on the same normalized b-horocycle cusp. -/
theorem original_opening_cutoff_agrees_with_funnel_on_closed_leaf_boundary
    (Γ : Subgroup SL(2,ℝ)) (hΓ : openingMatrix 0 ∈ Γ) (φ : OrbitSurface Γ → ℝ)
    {d b H : ℝ} (hd : 0 < d) (hb : 0 < b) (hH : 0 ≤ H)
    (hR : H+2+1/b < openingRibHeight d)
    (hφ : EqOn φ 1
      (WP.Geometry.HyperbolicCusps.cuspRegion Γ (Real.arsinh (b/2)) ⟨openingMatrix 0,hΓ⟩))
    (z : ℍ) (hRight : z.re ≤ 1) (hLeft : 0 ≤ d*(z.re^2+z.im^2)+z.re)
    (hAx : (z.re-1/2)^2+z.im^2 = openingAxisRadius d^2) :
    normalizedOpeningLeafCutoff Γ φ d (H+2+1/b) (z.re,z.im) = 1 := by
  have hStrip := original_opening_high_strip_plateau Γ hΓ hb hH φ hφ
  have hY : H+2+1/b ≤ z.im :=
    hR.le.trans (opening_closed_leaf_boundary_height hd z hRight hLeft hAx)
  unfold normalizedOpeningLeafCutoff
  split_ifs
  · rw [old_opening_plane_lift_projection]
    exact hStrip _ hY z.im_pos _
  · exact ite_eq_left hY

end WP.V5.CuspOpening
