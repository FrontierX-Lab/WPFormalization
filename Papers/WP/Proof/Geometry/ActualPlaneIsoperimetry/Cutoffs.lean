import Papers.WP.Proof.Geometry.ActualCompactCalibration.AreaDensity
import Papers.WP.Proof.Geometry.ActualPositiveBuffer.CuspBuffer
import Papers.WP.Proof.Geometry.HyperbolicHausdorffTransfer.ActualEuclidean
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Topology
open scoped ContDiff UpperHalfPlane ENNReal
namespace WP.V5.Stage1.PlaneArea
open WP.V5.Stage1.CompactCalibration

/-- Actual globally defined compact smooth tests; the existing genuine
cutoff construction is reused once, with BOTH scales increasing. -/
def planeCutoff (n:ℕ):ℂ → ℝ:=cuspCutoff (n+1:ℝ) (n+1:ℝ)

theorem planeCutoff_contDiff (n:ℕ):ContDiff ℝ (⊤:ℕ∞) (planeCutoff n):=
  cuspCutoff_contDiff _ _ (by positivity) (by positivity)

theorem planeCutoff_hasCompactSupport (n:ℕ):HasCompactSupport (planeCutoff n):=
  cuspCutoff_hasCompactSupport _ _ (by positivity) (by positivity)

theorem planeCutoff_tsupport_positive (n:ℕ):tsupport (planeCutoff n)⊆{w:ℂ|0<w.im}:=
  cuspCutoff_tsupport_positive _ _ (by positivity) (by positivity)

theorem planeCutoff_bounds (n:ℕ) (w:ℂ):0≤planeCutoff n w ∧ planeCutoff n w≤1:=
  cuspCutoff_bounds _ _ w

theorem planeCutoff_eventually_one (w:ℂ) (hw:0<w.im):
    ∀ᶠn:ℕ in atTop,planeCutoff n w=1:=cuspCutoff_diagonal_eventually_one w hw

/-- Uniform vertical logarithmic derivative bound for the ACTUAL tests.
The constant is chosen BEFORE all scales/points. No bound field is added. -/
theorem planeCutoff_uniform_vertical_log_bound:
    ∃C:ℝ,1≤C ∧ ∀(n:ℕ)(w:ℂ),0<w.im →
      |w.im*fderiv ℝ (planeCutoff n) w Complex.I|≤C/(n+1:ℝ):=by
  obtain ⟨C,hC,hbound⟩:=actual_cusp_cutoff_error_bound
  refine ⟨C,hC,?_⟩
  intro n w hw
  have h:=hbound (n+1:ℝ) (n+1:ℝ) (by positivity) w hw
  have he:|w.im*fderiv ℝ (planeCutoff n) w Complex.I|=
      |fderiv ℝ (planeCutoff n) w Complex.I/w.im| * w.im^2:=by
    rw [abs_mul,abs_div,abs_of_pos hw]
    field_simp
  rw [he]
  have hh:=mul_le_mul_of_nonneg_right h (sq_nonneg w.im)
  simpa only [planeCutoff,one_div,mul_assoc,inv_mul_cancel₀ (by positivity : w.im^2≠0),mul_one] using hh

end WP.V5.Stage1.PlaneArea
