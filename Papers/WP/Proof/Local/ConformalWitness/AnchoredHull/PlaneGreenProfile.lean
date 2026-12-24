import Papers.WP.Proof.Geometry.ActualOrbitalGreenDecay
import Papers.WP.Proof.Geometry.CayleyAreaChange
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-! The explicit plane term in the paper is harmonic in the original
upper-half-plane charts and has the correct normalized local pole. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set Filter Metric InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicArea
open WP.V5.Stage1.GeodesicFlow

private theorem tanh_half_eq_radial (r : ℝ) :
    Real.tanh (r/2) = (1-Real.exp (-r))/(1+Real.exp (-r)) := by
  have hE : Real.exp (-(r/2)) = Real.exp (r/2) * Real.exp (-r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.tanh_eq,hE,← mul_one_sub,← mul_one_add]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

private theorem tanh_half_pos {r : ℝ} (hr : 0 < r) : 0 < Real.tanh (r/2) := by
  rw [tanh_half_eq_radial]
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr))) (by positivity)

/-- The original radial term uses the logarithm of the actual centered
disk-coordinate modulus. -/
theorem planarGreenRadial_eq_log_tanh (r : ℝ) :
    planarGreenRadial r = -(2*Real.pi)⁻¹ * Real.log (Real.tanh (r/2)) := by
  rw [tanh_half_eq_radial]
  unfold planarGreenRadial
  rw [show (1+Real.exp (-r))/(1-Real.exp (-r)) =
    ((1-Real.exp (-r))/(1+Real.exp (-r)))⁻¹ by rw [inv_div], Real.log_inv]
  ring

theorem planarGreenRadial_pos {r : ℝ} (hr : 0 < r) : 0 < planarGreenRadial r := by
  rw [planarGreenRadial_eq_log_tanh,neg_mul]
  have h := Real.log_neg (tanh_half_pos hr) (Real.tanh_lt_one _)
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr (by positivity)) h)

/-- The upper bound on the normalized logarithmic remainder on the
original metric radius interval near the pole. -/
theorem planarGreenRadial_upper_log_remainder {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    planarGreenRadial r ≤ -(2*Real.pi)⁻¹ * Real.log r +
      (2*Real.pi)⁻¹ * Real.log (2*Real.cosh 1) := by
  have hC : Real.cosh (r/2) ≤ Real.cosh 1 := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (half_pos hr).le,abs_one]
    linarith only [hr₁]
  have hT : r / (2*Real.cosh 1) ≤ Real.tanh (r/2) := calc
    _ = (r/2) / Real.cosh 1 := by ring
    _ ≤ (r/2) / Real.cosh (r/2) := div_le_div_of_nonneg_left (half_pos hr).le
      (Real.cosh_pos _) hC
    _ ≤ _ := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_le_div_of_nonneg_right (Real.self_le_sinh_iff.mpr (half_pos hr).le) (Real.cosh_pos _).le
  have hLog := Real.log_le_log (by positivity : 0 < r / (2*Real.cosh 1)) hT
  rw [Real.log_div hr.ne' (by positivity : (2*Real.cosh 1) ≠ 0)] at hLog
  rw [planarGreenRadial_eq_log_tanh,neg_mul]
  have hM := mul_le_mul_of_nonneg_left hLog (show 0 ≤ (2*Real.pi)⁻¹ by positivity)
  rw [mul_sub] at hM
  linarith only [hM]

/-- The real original-plane Green kernel, read in the literal
upper-half-plane complex coordinates. Values outside that chart never enter. -/
def actualPlaneGreenLift (o : ℍ) (w : ℂ) : ℝ :=
  planarGreenRadial (dist (UpperHalfPlane.ofComplex w) o)

@[simp] theorem actualPlaneGreenLift_coe (o z : ℍ) :
    actualPlaneGreenLift o (z : ℂ) = planarGreenRadial (dist z o) := by
  unfold actualPlaneGreenLift
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos]

/-- Each explicit plane summand is harmonic away from its actual pole. -/
theorem actualPlaneGreenLift_harmonicAt (o z : ℍ) (hz : z ≠ o) :
    HarmonicAt (actualPlaneGreenLift o) (z : ℂ) := by
  obtain ⟨a,ha⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I o
  let A := Matrix.SpecialLinearGroup.mapGL ℝ a⁻¹
  let E (w : ℂ) : ℂ := ((A • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
  let F (w : ℂ) := (E w - Complex.I) / (E w + Complex.I)
  have hE : AnalyticAt ℂ E (z : ℂ) := UpperHalfPlane.analyticAt_smul (by simp [A]) z
  have hEN (w : ℍ) : E (w : ℂ) = ((a⁻¹ • w : ℍ) : ℂ) := by
    unfold E
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos w.im_pos]
    rfl
  have hFn (w : ℍ) : ‖F (w : ℂ)‖ = Real.tanh (dist w o / 2) := by
    unfold F
    rw [hEN]
    change ‖cayley (a⁻¹ • w)‖ = _
    rw [norm_cayley_eq_tanh,← (isometry_smul ℍ a).dist_eq,smul_inv_smul,ha]
  have hDen : E (z : ℂ) + Complex.I ≠ 0 := by rw [hEN]; exact cayley_denominator_ne_zero _
  have hF : AnalyticAt ℂ F (z : ℂ) :=
    (hE.sub analyticAt_const).div (hE.add analyticAt_const) hDen
  have hFne : F (z : ℂ) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hFn]
    exact tanh_half_pos (dist_pos.mpr hz)
  have hH := (hF.harmonicAt_log_norm hFne).const_smul (c := -(2*Real.pi)⁻¹)
  apply (harmonicAt_congr_nhds ?_).mp hH
  change ∀ᶠ w : ℂ in 𝓝 (z : ℂ),
    -(2*Real.pi)⁻¹ * Real.log ‖F w‖ = actualPlaneGreenLift o w
  rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z,Filter.eventually_map]
  exact Eventually.of_forall fun w => by
    rw [hFn,actualPlaneGreenLift_coe,planarGreenRadial_eq_log_tanh]

end WP.V5.Local.ConformalWitness.AnchoredHull
