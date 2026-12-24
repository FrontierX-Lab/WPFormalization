import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndChart

/-! Actual heights of translates of a parabolic orbit in an arbitrary frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology Filter
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Topology.FreePuncturedWinding
local notation "SL₂" => SL(2, ℝ)

private theorem frame_height (A : SL₂) (z : ℍ) :
    (A • z).im = z.im / ((A 1 0 * z.re + A 1 1) ^ 2 + (A 1 0 * z.im) ^ 2) := by
  simp only [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq,
    Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, abs_one, one_mul]
  simp [UpperHalfPlane.denom, Complex.normSq_apply, sq]

theorem late_square {c : ℝ} (hc : c ≠ 0) (b m : ℝ) :
    ∀ᶠ n : ℕ in atTop, m < (c * n + b) ^ 2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((|m| + |b| + 1) / |c|)
  filter_upwards [eventually_ge_atTop N] with n hn
  have he : |m| + |b| + 1 < (n : ℝ) * |c| :=
    (div_lt_iff₀ (abs_pos.mpr hc)).mp (hN.trans_le (by exact_mod_cast hn))
  have hh := abs_sub (c * n + b) b
  rw [add_sub_cancel_right,abs_mul,show |(n : ℝ)| = n from abs_of_nonneg (by positivity),
    mul_comm |c|] at hh
  have hp : |m| + 1 < |c * n + b| := by linarith
  nlinarith [le_abs_self m, sq_abs (c * n + b), abs_nonneg m]

theorem orbit_height_low (A : SL₂) (z : ℍ) (hc : A 1 0 ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (A • ((n : ℝ) +ᵥ z)).im < ε := by
  filter_upwards [late_square hc (A 1 0 * z.re + A 1 1) (z.im / ε)] with n hn
  rw [frame_height]
  have h := horizontalCoordinates_vadd (n : ℝ) z
  have hx : ((n : ℝ) +ᵥ z).re = n + z.re := congrArg Prod.fst h
  have hy : ((n : ℝ) +ᵥ z).im = z.im :=
    Real.log_injOn_pos ((n : ℝ) +ᵥ z).im_pos z.im_pos (congrArg Prod.snd h)
  rw [hx, hy, mul_add, add_assoc]
  have hp := z.im_pos
  have hd := hn.trans_le (le_add_of_nonneg_right (sq_nonneg (A 1 0 * z.im)))
  exact (div_lt_iff₀ ((div_pos hp he).trans hd)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hd)

theorem orbit_height_weak (A : SL₂) (z : ℍ) :
    ∀ᶠ n : ℕ in atTop, (A • ((n : ℝ) +ᵥ z)).im ≤ (A • z).im := by
  by_cases h : A 1 0 = 0
  · filter_upwards with n
    have hy : ((n : ℝ) +ᵥ z).im = z.im :=
      Real.log_injOn_pos ((n : ℝ) +ᵥ z).im_pos z.im_pos
        (congrArg Prod.snd (horizontalCoordinates_vadd (n : ℝ) z))
    simp [frame_height, h, hy]
  exact (orbit_height_low A z h (A • z).im_pos).mono fun _ x => x.le

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
