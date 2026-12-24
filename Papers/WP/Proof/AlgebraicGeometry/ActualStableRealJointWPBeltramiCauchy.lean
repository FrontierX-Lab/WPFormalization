import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiDisk

/-! Cauchy continuation of a continuous family of linear observations. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {r : ℝ} {A : ℂ → B →L[ℂ] ℂ}

def extension (r : ℝ) (A : ℂ → B →L[ℂ] ℂ) (z : ℂ) : B →L[ℂ] ℂ :=
  (2 * π * I)⁻¹ • circleIntegral (fun w => (w - z)⁻¹ • A w) 0 r

private theorem off_circle {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    z ∉ sphere 0 |r| := by
  rw [mem_sphere_zero_iff_norm]
  exact (lt_of_lt_of_le (mem_ball_zero_iff.mp hz) (le_abs_self r)).ne

theorem extension_analytic (h : Continuous A) :
    AnalyticOnNhd ℂ (extension r A) (ball 0 r) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  have ht := Complex.hasDerivAt_circleIntegral_sub_inv_smul
    (h.continuousOn.circleIntegrable' (c := 0) (R := r)) (off_circle hz)
  exact (ht.differentiableAt.const_smul ((2 * π * I)⁻¹)).differentiableWithinAt

theorem extension_apply (h : Continuous A) {z : ℂ} (hz : z ∈ ball 0 r)
    (b : B) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (closedBall 0 r))
    (he : ∀ w ∈ sphere 0 r, A w b = f w) :
    extension r A z b = f z := by
  have hi : CircleIntegrable (fun w => (w - z)⁻¹ • A w) 0 r :=
    (circleIntegrable_sub_inv_iff.mpr (.inr (off_circle hz))).smul_continuousOn h.continuousOn
  have hr := lt_of_le_of_lt (norm_nonneg z) (mem_ball_zero_iff.mp hz)
  have ha : circleIntegral (fun w => (w - z)⁻¹ • A w) 0 r b =
      circleIntegral (fun w => (w - z)⁻¹ • A w b) 0 r := by
    rw [circleIntegral, circleIntegral, ContinuousLinearMap.intervalIntegral_apply hi.out]
    simp only [smul_apply]
  rw [extension, smul_apply, ha]
  have hd := (hf.mono closure_ball_subset_closedBall).diffContOnCl
  refine Eq.trans ?_ (hd.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz)
  apply congrArg ((2 * π * I)⁻¹ • ·)
  exact circleIntegral.integral_congr hr.le fun w hw => by rw [he w hw]

end WP.Analysis.PlanarRegularity.Beltrami
