import Papers.WP.Proof.Geometry.ActualFilledCurvature.Laplacian

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledCurvature
open WP.V5.Geometry.ConformalNormal Set Filter InnerProductSpace
open scoped _root_.Topology ContDiff

/-- Exact Laplacian chain rule under a genuine holomorphic coordinate.
The acceleration cancels by harmonicity; the Hessian trace scales by
squared norm of the actual complex derivative. -/
theorem euclideanLaplacian_comp_analytic (f : ℂ→ℝ) (g : ℂ→ℂ) (z : ℂ)
    (hf : ContDiffAt ℝ 2 f (g z)) (hg : AnalyticAt ℂ g z) :
    euclideanLaplacian (f ∘ g) z = ‖deriv g z‖^2*euclideanLaplacian f (g z) := by
  have hgs : ContDiffAt ℝ 2 g z := (hg.contDiffAt (n:=2)).restrict_scalars ℝ
  have hgg : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hgs.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hd (v:ℂ) : fderiv ℝ g z v = v*deriv g z := by
    rw [(hg.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  have hdd (v:ℂ) : fderiv ℝ (fun w => fderiv ℝ g w v) z v =
      fderiv ℝ (fderiv ℝ g) z v v := by
    rw [fderiv_clm_apply hgg (differentiableAt_const v)]
    simp
  have hzero : fderiv ℝ (fun w => fderiv ℝ g w 1) z 1 +
      fderiv ℝ (fun w => fderiv ℝ g w Complex.I) z Complex.I = 0 := by
    rw [hdd,hdd]
    have h := hg.harmonicAt.2.self_of_nhds
    simpa only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,Pi.zero_apply] using h
  have hftrace : fderiv ℝ (fderiv ℝ f) (g z) 1 1 +
      fderiv ℝ (fderiv ℝ f) (g z) Complex.I Complex.I = euclideanLaplacian f (g z) := by
    rw [euclideanLaplacian_eq f (g z) hf]
    simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold euclideanLaplacian
  rw [directional_second_comp f g z 1 hf hgs,directional_second_comp f g z Complex.I hf hgs]
  calc
    _ = fderiv ℝ f (g z)
        (fderiv ℝ (fun w => fderiv ℝ g w 1) z 1+
          fderiv ℝ (fun w => fderiv ℝ g w Complex.I) z Complex.I) +
        (fderiv ℝ (fderiv ℝ f) (g z) (deriv g z) (deriv g z)+
          fderiv ℝ (fderiv ℝ f) (g z) (Complex.I*deriv g z) (Complex.I*deriv g z)) := by
      rw [hd,hd,one_mul,map_add]
      ring
    _ = _ := by
      rw [hzero,map_zero,zero_add,conformal_bilinear_trace,hftrace]
      rfl

/-- Actual conformal coefficient law implies actual curvature equality.
The Jacobian's logarithm is proved harmonic from the analytic derivative;
it is not an added invariance or curvature field. -/
theorem coefficient_curvature_change (w v : ℂ→ℝ) (g : ℂ→ℂ) (z : ℂ)
    (hg : AnalyticAt ℂ g z) (hg0 : deriv g z≠0)
    (hv : ContDiffAt ℝ 2 v (g z)) (hv0 : 0<v (g z))
    (hw : w =ᶠ[𝓝 z] (fun q => v (g q)*‖deriv g q‖^2)) :
    -euclideanLaplacian (fun q => Real.log (w q)) z/(2*w z) =
      -euclideanLaplacian (fun q => Real.log (v q)) (g z)/(2*v (g z)) := by
  have hlv : ContDiffAt ℝ 2 (fun q => Real.log (v q)) (g z) := hv.log hv0.ne'
  have hcomp : ContDiffAt ℝ 2 ((fun q => Real.log (v q)) ∘ g) z :=
    hlv.comp z ((hg.contDiffAt (n:=2)).restrict_scalars ℝ)
  have hlogd := hg.deriv.harmonicAt_log_norm hg0
  have hnormN : ∀ᶠ q in 𝓝 z, deriv g q≠0 := hg.deriv.continuousAt.eventually_ne hg0
  have hvN : ∀ᶠ q in 𝓝 z, v (g q)>0 := (hv.continuousAt.comp hg.continuousAt).eventually (lt_mem_nhds hv0)
  have hlog : (fun q => Real.log (w q)) =ᶠ[𝓝 z]
      (fun q => Real.log (v (g q)) + 2*Real.log ‖deriv g q‖) := by
    filter_upwards [hw,hnormN,hvN] with q hq hdq hvq
    rw [hq,Real.log_mul hvq.ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr hdq)),Real.log_pow]
    norm_num
  have hsum : ContDiffAt ℝ 2 (fun q => Real.log (v (g q))+2*Real.log ‖deriv g q‖) z :=
    hcomp.add (contDiffAt_const.mul hlogd.1)
  have hlogw : ContDiffAt ℝ 2 (fun q => Real.log (w q)) z := hsum.congr_of_eventuallyEq hlog
  have hlap : euclideanLaplacian (fun q => Real.log (w q)) z =
      ‖deriv g z‖^2*euclideanLaplacian (fun q => Real.log (v q)) (g z) := by
    rw [euclideanLaplacian_eq _ _ hlogw]
    rw [(laplacian_congr_nhds hlog).self_of_nhds]
    have hadd : (Laplacian.laplacian (fun q => Real.log (v (g q))+2*Real.log ‖deriv g q‖)) z =
      Laplacian.laplacian ((fun q => Real.log (v q)) ∘ g) z +
        Laplacian.laplacian (fun q => (2:ℝ)*Real.log ‖deriv g q‖) z :=
      hcomp.laplacian_add (contDiffAt_const.mul hlogd.1)
    rw [hadd]
    rw [show (Laplacian.laplacian (fun q => (2:ℝ)*Real.log ‖deriv g q‖)) z =
      2*Laplacian.laplacian (fun q => Real.log ‖deriv g q‖) z from laplacian_smul (2:ℝ) hlogd.1]
    have hz : Laplacian.laplacian (fun q => Real.log ‖deriv g q‖) z = 0 := hlogd.2.self_of_nhds
    simp only [hz,mul_zero,add_zero]
    rw [←euclideanLaplacian_eq _ _ hcomp,euclideanLaplacian_comp_analytic _ g z hlv hg]
  rw [hlap,hw.self_of_nhds]
  field_simp [hv0.ne',pow_ne_zero 2 (norm_ne_zero_iff.mpr hg0)]
end WP.V5.Spectral.FilledCurvature
