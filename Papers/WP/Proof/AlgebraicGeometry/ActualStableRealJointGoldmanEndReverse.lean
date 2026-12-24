import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndPositive

/-! Reverse translates cannot stay strictly above their original height. -/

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

theorem reverse_height (A : SL₂) (z : ℍ) :
    ∀ᶠ n : ℕ in atTop, (A • ((-(n : ℝ)) +ᵥ z)).im ≤ (A • z).im := by
  have hh (w : ℍ) :
      (A • w).im = w.im / ((A 1 0 * w.re + A 1 1) ^ 2 + (A 1 0 * w.im) ^ 2) := by
    simp only [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq,
      Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, abs_one, one_mul]
    simp [UpperHalfPlane.denom, Complex.normSq_apply, sq]
  have hs : ∀ᶠ n : ℕ in atTop, (A 1 0 * z.re + A 1 1) ^ 2 ≤
      (-A 1 0 * n + (A 1 0 * z.re + A 1 1)) ^ 2 := by
    by_cases h : A 1 0 = 0
    · simp [h]
    exact (late_square (neg_ne_zero.mpr h) _ _).mono fun _ he => he.le
  filter_upwards [hs] with n hn
  have ht := horizontalCoordinates_vadd (-(n : ℝ)) z
  have hx : ((-(n : ℝ)) +ᵥ z).re = -n + z.re := congrArg Prod.fst ht
  have hy : ((-(n : ℝ)) +ᵥ z).im = z.im :=
    Real.log_injOn_pos ((-(n : ℝ)) +ᵥ z).im_pos z.im_pos (congrArg Prod.snd ht)
  rw [hh,hh,hx,hy,mul_add,mul_neg,← neg_mul,add_assoc]
  have hd : 0 < (A 1 0 * z.re + A 1 1) ^ 2 + (A 1 0 * z.im) ^ 2 := by
    by_contra! h
    have hp := (A • z).im_pos
    rw [hh] at hp
    exact hp.not_ge (div_nonpos_of_nonneg_of_nonpos z.im_pos.le h)
  exact div_le_div_of_nonneg_left z.im_pos.le hd (add_le_add_left hn _)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
