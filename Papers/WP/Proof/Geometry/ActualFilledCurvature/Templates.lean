import Papers.WP.Proof.Geometry.ActualFilledCurvature.ConformalChange

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledCurvature
open WP.V5.Geometry.ConformalNormal WP.V5.Spectral.FilledCapWeight
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.CollarGeometry
open WP.V5.Spectral.CollarInflation Set Filter
open scoped _root_.Topology ContDiff

lemma euclideanLaplacian_continuousAt (f : ℂ→ℝ) (z : ℂ) (hf : ContDiffAt ℝ 2 f z) :
    ContinuousAt (euclideanLaplacian f) z := by
  have h1 : ContDiffAt ℝ 1 (fun q => fderiv ℝ f q 1) z :=
    (hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  have hI : ContDiffAt ℝ 1 (fun q => fderiv ℝ f q Complex.I) z :=
    (hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  exact ((h1.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).add
    ((hI.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const)

/-- A SINGLE curvature bound for the actual coefficient of the ENTIRE
original stock center chart. This includes zero and the closed exterior
buffer; its constants precede every source surface and cusp label. -/
theorem fixed_stock_center_curvature_bound : ∃K:ℝ,0<K ∧ ∀z:ℂ,‖z‖≤fillRadius→
    |-euclideanLaplacian (fun q => Real.log (centerWeight q)) z/(2*centerWeight z)|≤K := by
  let F : ℂ→ℝ := fun z => -euclideanLaplacian (fun q => Real.log (centerWeight q)) z/(2*centerWeight z)
  have hcont : ContinuousOn F (Metric.closedBall (0:ℂ) fillRadius) := by
    intro z hz
    have hnorm : ‖z‖≤fillRadius := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    have hW := centerWeight_smoothAt z hnorm
    have hlog : ContDiffAt ℝ 2 (fun q => Real.log (centerWeight q)) z :=
      (hW.of_le (by simp)).log (centerWeight_positive z).ne'
    exact (((euclideanLaplacian_continuousAt _ z hlog).neg).div
      (continuousAt_const.mul hW.continuousAt) (mul_ne_zero (by norm_num) (centerWeight_positive z).ne')).continuousWithinAt
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:ℂ) fillRadius).exists_bound_of_continuousOn hcont
  refine ⟨max K 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro z hz
  have hbound : |F z|≤K := by
    simpa only [Real.norm_eq_abs] using hK z
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
  exact hbound.trans (le_max_left _ _)

/-- The actual physical collar formula has exactly the normal interface's
`-Delta log(w)/(2w)` value, with w=F² and the positive t+i theta chart. -/
theorem physical_collar_normal_curvature (b ell : ℝ) (hb:0<b) (z:ℂ)
    (hz:-(Real.pi/2)<ell*z.re ∧ ell*z.re<Real.pi/2) :
    -euclideanLaplacian (fun q => Real.log ((isothermalInflatedDensity b ell q.re)^2)) z/
      (2*(isothermalInflatedDensity b ell z.re)^2) = physicalCollarCurvature b ell z := by
  have hW := (isothermal_inflated_smoothAt b ell z hz).pow 2
  have hlog : ContDiffAt ℝ 2 (fun q => Real.log ((isothermalInflatedDensity b ell q.re)^2)) z :=
    (hW.of_le (by simp)).log (pow_ne_zero 2 (isothermal_inflated_positive b ell z.re hb).ne')
  rw [euclideanLaplacian_eq _ _ hlog]
  exact (actual_collar_curvature_normal_weight b ell hb z hz).symm

/-- ONE bound before ALL widths and positive actual waists, retaining
complete physical collar domains and both sides. -/
theorem physical_collar_normal_curvature_uniform : ∃K:ℝ,0<K ∧ ∀b ell:ℝ,0<b→0<ell→∀z:ℂ,
    (-(Real.pi/2)<ell*z.re ∧ ell*z.re<Real.pi/2)→
    |-euclideanLaplacian (fun q => Real.log ((isothermalInflatedDensity b ell q.re)^2)) z/
      (2*(isothermalInflatedDensity b ell z.re)^2)|≤K := by
  obtain ⟨K,hK,hbound⟩ := actual_collar_curvature_uniform
  exact ⟨K,hK,fun b ell hb hell z hz => by
    rw [physical_collar_normal_curvature b ell hb z hz]
    exact hbound b ell hb hell z hz⟩
end WP.V5.Spectral.FilledCurvature
