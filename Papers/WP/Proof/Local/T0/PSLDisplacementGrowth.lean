import Papers.WP.Proof.Geometry.HyperbolicDisplacementCoordinates
import Papers.WP.Proof.Geometry.SmallDisplacementCommute
import Papers.WP.Proof.Local.BallBorel.NonellipticTraceProof

/-! Exact Poincaré displacement growth for an actual nonelliptic element. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.RootedHolonomy

open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.Geometry.HyperbolicMargulis

private theorem cosh_sub_one_eq (t : ℝ) :
    Real.cosh t - 1 = 2 * Real.sinh (t / 2) ^ 2 := by
  calc
    _ = Real.cosh (2 * (t / 2)) - 1 := by rw [show 2 * (t / 2) = t by ring]
    _ = _ := by rw [Real.cosh_two_mul, Real.cosh_sq']; ring

private theorem sinh_diagonal_half_dist (L : ℝ) (z : ℍ) :
    Real.sinh (dist z (diagonal L • z) / 2) =
      |Real.sinh (L / 2)| * Real.cosh (infDist z (range axis)) := by
  apply (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr (by positivity))
    (mul_nonneg (abs_nonneg _) (Real.cosh_pos _).le)).mp
  rw [mul_pow, sq_abs, infDist_axis, Real.cosh_sq', Real.sinh_arsinh, sq_abs]
  have h := WP.Geometry.HyperbolicCompactCore.cosh_diagonal_displacement L z
  calc
    _ = (Real.cosh (dist z (diagonal L • z)) - 1) / 2 := by rw [cosh_sub_one_eq]; ring
    _ = (Real.cosh L - 1) / 2 * (1 + (z.re / z.im) ^ 2) := by rw [h]; ring
    _ = _ := by rw [cosh_sub_one_eq]; ring

private theorem cosh_axis_distance_growth (x y : ℍ) :
    Real.cosh (infDist y (range axis)) ≤
      Real.exp (dist x y) * Real.cosh (infDist x (range axis)) := by
  let t := infDist x (range axis)
  let r := dist x y
  have ht : 0 ≤ t := infDist_nonneg
  have hr : 0 ≤ r := dist_nonneg
  have hy : infDist y (range axis) ≤ t + r := by
    dsimp [t, r]
    rw [dist_comm x y]
    exact infDist_le_infDist_add_dist
  calc
    _ ≤ Real.cosh (t + r) := by
      apply Real.cosh_le_cosh.mpr
      rwa [abs_of_nonneg infDist_nonneg, abs_of_nonneg (add_nonneg ht hr)]
    _ = Real.cosh t * Real.cosh r + Real.sinh t * Real.sinh r := Real.cosh_add _ _
    _ ≤ Real.cosh t * Real.cosh r + Real.cosh t * Real.sinh r := by
      have hst : Real.sinh t ≤ Real.cosh t := by
        rw [Real.sinh_eq, Real.cosh_eq]
        linarith [Real.exp_pos (-t)]
      gcongr
    _ = _ := by rw [← mul_add, add_comm (Real.cosh r), Real.sinh_add_cosh]; ring

private theorem sinh_unipotent_half_dist (s : ℝ) (z : ℍ) :
    Real.sinh (dist z (unipotent s • z) / 2) = |s| / (2 * z.im) := by
  rw [unipotent_smul, UpperHalfPlane.sinh_half_dist, UpperHalfPlane.vadd_im,
    Real.sqrt_mul_self z.im_pos.le, Complex.dist_eq, UpperHalfPlane.coe_vadd]
  have he : (z : ℂ) - ((s : ℂ) + (z : ℂ)) = -(s : ℂ) := by ring
  rw [he, norm_neg, Complex.norm_real, Real.norm_eq_abs]

private theorem sinh_unipotent_growth (s : ℝ) (x y : ℍ) :
    Real.sinh (dist y (unipotent s • y) / 2) ≤
      Real.exp (dist x y) * Real.sinh (dist x (unipotent s • x) / 2) := by
  have hlog : Real.log x.im - Real.log y.im ≤ dist x y :=
    (le_abs_self _).trans (by simpa only [Real.dist_eq] using UpperHalfPlane.dist_log_im_le x y)
  have hratio : x.im / y.im ≤ Real.exp (dist x y) := by
    have := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_sub, Real.exp_log x.im_pos, Real.exp_log y.im_pos] at this
  rw [sinh_unipotent_half_dist, sinh_unipotent_half_dist]
  calc
    _ = (x.im / y.im) * (|s| / (2 * x.im)) := by
      field_simp [x.im_ne_zero, y.im_ne_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)

/-- The Poincaré half-displacement is log-Lipschitz with constant one for
every real matrix with nonelliptic trace. Both signs of the lift are allowed. -/
theorem sinh_half_displacement_growth_of_nonelliptic (a : SL(2, ℝ))
    (ha : 2 ≤ |Matrix.trace a.val|) (x y : ℍ) :
    Real.sinh (dist y (a • y) / 2) ≤
      Real.exp (dist x y) * Real.sinh (dist x (a • x) / 2) := by
  rcases lt_or_eq_of_le ha with h | h
  · rw [displacement_via_conjugator a h y, displacement_via_conjugator a h x,
      sinh_diagonal_half_dist, sinh_diagonal_half_dist]
    have growth := cosh_axis_distance_growth ((Classification.conjugator a h)⁻¹ • x)
      ((Classification.conjugator a h)⁻¹ • y)
    rw [(isometry_smul ℍ (Classification.conjugator a h)⁻¹).dist_eq] at growth
    exact (mul_le_mul_of_nonneg_left growth (abs_nonneg _)).trans_eq (by ring)
  · obtain ⟨P, s, hframe⟩ := exists_signed_unipotent_frame a h.symm
    have hd (z : ℍ) :
        dist z (a • z) = dist (P⁻¹ • z) (unipotent s • (P⁻¹ • z)) := by
      rw [← (isometry_smul ℍ P⁻¹).dist_eq z (a • z)]
      have he : P⁻¹ • (a • z) = inFrame P a • (P⁻¹ • z) := by
        simp only [inFrame, mul_smul, smul_inv_smul]
      rw [he]
      rcases hframe with h | h
      · rw [h]
      · rw [h, WP.Geometry.HyperbolicModel.Axial.neg_smul]
    rw [hd y, hd x]
    have growth := sinh_unipotent_growth s (P⁻¹ • x) (P⁻¹ • y)
    rwa [(isometry_smul ℍ P⁻¹).dist_eq] at growth

/-- The same sharp bound on the original free PSL action, without choosing
a homomorphic lift of the deck group. -/
theorem sinh_half_displacement_growth (Γ : Subgroup G)
    [IsCancelSMul Γ ℍ] (a : G) (ha : a ∈ Γ) (hne : a ≠ 1) (x y : ℍ) :
    Real.sinh (dist y (a • y) / 2) ≤
      Real.exp (dist x y) * Real.sinh (dist x (a • x) / 2) := by
  obtain ⟨A, rfl⟩ := Quotient.mk_surjective a
  have htrace : 2 ≤ |Matrix.trace A.val| := by
    by_contra! htr
    obtain ⟨z, hz⟩ :=
      WP.V5.Local.NonellipticTraceProof.exists_fixedPoint_of_abs_trace_lt_two A htr
    have he : (⟨QuotientGroup.mk A, ha⟩ : Γ) = 1 :=
      IsCancelSMul.eq_one_of_smul (show (⟨QuotientGroup.mk A, ha⟩ : Γ) • z = z from hz)
    exact hne (congrArg (fun g : Γ => (g : G)) he)
  exact sinh_half_displacement_growth_of_nonelliptic A htrace x y

end WP.V5.RootedHolonomy
