import Papers.WP.Proof.Analysis.Cohomology.ChartPartition
import Papers.WP.Proof.Analysis.Cohomology.ComplexInversionIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! An actual unit-integral smooth density supported in the overlap, and its
true orientation-preserving reciprocal pullback. -/
noncomputable section
namespace WP.Geometry.ProjectiveH2Construction
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology

 def overlapBump : ContDiffBump (1 : ℂ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
 def unitDensity : ℂ → ℝ := overlapBump.normed volume

 theorem unitDensity_smooth : ContDiff ℝ ∞ unitDensity := overlapBump.contDiff_normed
 theorem unitDensity_compact : HasCompactSupport unitDensity := overlapBump.hasCompactSupport_normed
 theorem unitDensity_integral : (∫ z : ℂ, unitDensity z) = 1 := overlapBump.integral_normed

 theorem unitDensity_zero_small {z : ℂ} (hz : ‖z‖ ≤ 1/4) : unitDensity z = 0 := by
  have hdist : (1/2 : ℝ) ≤ dist z 1 := by
    have ht := dist_triangle (1 : ℂ) z 0
    simp only [dist_zero_right, norm_one, dist_comm (1 : ℂ) z] at ht
    linarith
  have he := overlapBump.zero_of_le_dist (by exact hdist)
  change overlapBump z / (∫ x : ℂ, overlapBump x) = 0
  rw [he, zero_div]

 theorem unitDensity_zero_large {z : ℂ} (hz : 2 ≤ ‖z‖) : unitDensity z = 0 := by
  have hdist : (1/2 : ℝ) ≤ dist z 1 := by
    have ht := dist_triangle z (1 : ℂ) 0
    simp only [dist_zero_right, norm_one] at ht
    linarith
  have he := overlapBump.zero_of_le_dist (by exact hdist)
  change overlapBump z / (∫ x : ℂ, overlapBump x) = 0
  rw [he, zero_div]

 def inverseJacobian (z : ℂ) : ℝ := (Complex.normSq z⁻¹)^2
 def inverseUnitDensity (z : ℂ) : ℝ := inverseJacobian z * unitDensity z⁻¹

 theorem inverseJacobian_norm (z : ℂ) : inverseJacobian z = ‖z‖⁻¹ ^ 4 := by
  simp only [inverseJacobian, Complex.normSq_eq_norm_sq, norm_inv, ← pow_mul]

 theorem inverseJacobian_smoothAt (z : ℂ) (hz : z ≠ 0) : ContDiffAt ℝ ∞ inverseJacobian z := by
  have hi : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) z := contDiffAt_id.inv hz
  have hr := Complex.reCLM.contDiff.contDiffAt.comp z hi
  have hm := Complex.imCLM.contDiff.contDiffAt.comp z hi
  change ContDiffAt ℝ ∞ (fun x : ℂ => ((x⁻¹).re * (x⁻¹).re + (x⁻¹).im * (x⁻¹).im)^2) z
  exact ((hr.mul hr).add (hm.mul hm)).pow 2

 theorem inverseUnitDensity_zero_small {z : ℂ} (hz : ‖z‖ < 1/2) : inverseUnitDensity z = 0 := by
  by_cases hz0 : z = 0
  · subst z
    simp [inverseUnitDensity, inverseJacobian]
  · have hlarge : 2 ≤ ‖z⁻¹‖ := by
      rw [norm_inv]
      have hh := (inv_lt_inv₀ (by norm_num : 0 < (1/2 : ℝ)) (norm_pos_iff.mpr hz0)).mpr hz
      norm_num at hh
      exact hh.le
    rw [inverseUnitDensity, unitDensity_zero_large hlarge, mul_zero]

 theorem inverseUnitDensity_smooth : ContDiff ℝ ∞ inverseUnitDensity := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/2)] with x hx
    exact inverseUnitDensity_zero_small (by simpa only [mem_ball_zero_iff] using hx)
  · exact (inverseJacobian_smoothAt z hz).mul
      (unitDensity_smooth.contDiffAt.comp z (contDiffAt_id.inv hz))

 theorem inverseUnitDensity_zero_large {z : ℂ} (hz : 4 ≤ ‖z‖) : inverseUnitDensity z = 0 := by
  have hs : ‖z⁻¹‖ ≤ 1/4 := by
    rw [norm_inv]
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 4) hz
  rw [inverseUnitDensity, unitDensity_zero_small hs, mul_zero]

 theorem inverseUnitDensity_compact : HasCompactSupport inverseUnitDensity := by
  apply (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  apply mem_closedBall_zero_iff.mpr
  by_contra h
  exact hz (inverseUnitDensity_zero_large (le_of_lt (lt_of_not_ge h)))

 theorem inverseJacobian_inverse (z : ℂ) (hz : z ≠ 0) :
    inverseJacobian z * inverseJacobian z⁻¹ = 1 := by
  rw [inverseJacobian_norm, inverseJacobian_norm, norm_inv, inv_inv, ← mul_pow,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_pow]

 theorem inverseUnitDensity_pullback (z : ℂ) (hz : z ≠ 0) :
    inverseJacobian z * inverseUnitDensity z⁻¹ = unitDensity z := by
  rw [inverseUnitDensity, inv_inv, ← mul_assoc, inverseJacobian_inverse z hz, one_mul]

 theorem inverseUnitDensity_integral : (∫ z : ℂ, inverseUnitDensity z) = 1 := by
  have he : inverseUnitDensity = fun z : ℂ => (‖z‖⁻¹ ^ 4 : ℝ) • unitDensity z⁻¹ := by
    funext z
    rw [inverseUnitDensity, inverseJacobian_norm]
    rfl
  rw [he, ComplexInversion.integral_inverse, unitDensity_integral]

end WP.Geometry.ProjectiveH2Construction
