import Papers.WP.Proof.Geometry.CuspOpeningNativeWedge

/-! The retained wedge is exactly the original exterior of the
curved rib clipped by the physical boundary axis. At small length
the far branch is completely outside the core. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening
open WP.V5.Stage1.FermiCollar.ClassicalTargets

private theorem positive_rib_root_on_axis_interior {d x y : ℝ} (hd : 0 < d)
    (hDR : d*openingAxisRadius d ≤ 1/4)
    (hY : 0 < y) (hAxis : (x-1/2)^2+y^2 < openingAxisRadius d^2) :
    0 < 2*d*x+1 ∧ y < openingAxisRadius d := by
  have hR := openingAxisRadius_pos hd
  have hy : y < openingAxisRadius d := (sq_lt_sq₀ hY.le hR.le).mp
    ((le_add_of_nonneg_left (sq_nonneg (x-1/2))).trans_lt hAxis)
  have hx : |x-1/2| < openingAxisRadius d := (sq_lt_sq₀ (abs_nonneg _) hR.le).mp (by
    rw [sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg y)).trans_lt hAxis)
  have hXL : 1/2-openingAxisRadius d < x := by linarith only [(abs_lt.mp hx).1]
  have hMul := mul_lt_mul_of_pos_left hXL hd
  exact ⟨by nlinarith only [hMul,hDR,hd],hy⟩

/-- The native retained wedge is the complete near-zero component
after axis clipping, described directly by the two original geodesic
inequalities. No far-root piece survives the physical clipping. -/
theorem native_opening_wedge_eq_physical_axis_clip {d : ℝ} (hd : 0 < d)
    (hDR : d*openingAxisRadius d ≤ 1/4) :
    nativeOpeningWedge d = {z : ℍ | z.re < 0 ∧
      0 < d*(z.re^2+z.im^2) + z.re ∧
      (z.re-1/2)^2+z.im^2 < openingAxisRadius d^2} := by
  ext z
  have hRib (hAxis : (z.re-1/2)^2+z.im^2 < openingAxisRadius d^2) :
      -wedgeWidth d z.im < z.re ↔ 0 < d*(z.re^2+z.im^2)+z.re := by
    obtain ⟨hPos,hY⟩ := positive_rib_root_on_axis_interior hd hDR z.im_pos hAxis
    have hDy : d*z.im ≤ 1/4 := (mul_le_mul_of_nonneg_left hY.le hd.le).trans hDR
    have hRad : 0 ≤ 1-4*d^2*z.im^2 := (by norm_num : (0:ℝ)≤3/4).trans
      (radicand_bounds hd z.im_pos.le hDy).1
    calc
      _ ↔ Real.sqrt (1-4*d^2*z.im^2) < 2*d*z.re+1 := by
        rw [wedgeWidth,←neg_div,div_lt_iff₀ (by positivity : 0 < 2*d)]
        constructor <;> intro h <;> nlinarith only [h]
      _ ↔ (Real.sqrt (1-4*d^2*z.im^2))^2 < (2*d*z.re+1)^2 :=
        (sq_lt_sq₀ (Real.sqrt_nonneg _) hPos.le).symm
      _ ↔ 0 < (2*d*z.re+1)^2-(1-4*d^2*z.im^2) := by
        rw [Real.sq_sqrt hRad]
        exact sub_pos.symm
      _ ↔ _ := by
        rw [show (2*d*z.re+1)^2-(1-4*d^2*z.im^2) =
          4*d*(d*(z.re^2+z.im^2)+z.re) by ring]
        exact mul_pos_iff_of_pos_left (by positivity)
  constructor
  · intro hz
    exact ⟨hz.1.2.2,(hRib hz.2).mp hz.1.2.1,hz.2⟩
  · intro hz
    exact ⟨⟨⟨z.im_pos,
      (positive_rib_root_on_axis_interior hd hDR z.im_pos hz.2.2).2⟩,
      (hRib hz.2.2).mpr hz.2.1,hz.1⟩,hz.2.2⟩

end WP.V5.CuspOpening
