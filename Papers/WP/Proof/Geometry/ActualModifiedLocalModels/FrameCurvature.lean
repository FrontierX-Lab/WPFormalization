import Papers.WP.Proof.Geometry.ActualModifiedLocalModels.PhysicalWeight

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ModifiedLocalModels
open WP.V5.Spectral.RelativeCollar WP.V5.Spectral.ShortCollarSelection
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.CollarGeometry
open WP.V5.Spectral.CollarInflation WP.V5.Spectral.FilledCurvature
open WP.V5.Geometry.ConformalNormal
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar Set Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology Manifold ContDiff

lemma frameIsothermal_surjective (P:SL(2,ℝ)) (ell:ℝ) (hell:0<ell) (z:ℂ) (hz:0<z.im) :
    ∃w:ℂ, (-(Real.pi/2)<ell*w.re ∧ ell*w.re<Real.pi/2) ∧ frameIsothermal P ell w=z := by
  let x := P⁻¹ • UpperHalfPlane.ofComplex z
  let p := (physicalFermiHomeomorph ell hell.ne').symm x
  have hp : fermiPoint p.1 (ell*p.2)=x := (physicalFermiHomeomorph ell hell.ne').apply_symm_apply x
  let w : ℂ := (isothermalHeight ell p.1:ℂ)+(p.2:ℂ)*Complex.I
  have hw : w.re=isothermalHeight ell p.1 := by simp [w]
  refine ⟨w,hw ▸ isothermal_height_range ell p.1 hell.ne',?_⟩
  have hraw : UpperHalfPlane.ofComplex (rawIsothermalPoint ell w)=fermiPoint p.1 (ell*p.2) := by
    rw [show rawIsothermalPoint ell w=(fermiPoint p.1 (ell*p.2):ℂ) from
      (actual_fermi_point_isothermal ell p.1 p.2 hell.ne').symm,UpperHalfPlane.ofComplex_apply]
  change ((P • UpperHalfPlane.ofComplex (rawIsothermalPoint ell w):ℍ):ℂ)=z
  rw [hraw,hp]
  change ((P • (P⁻¹ • UpperHalfPlane.ofComplex z):ℍ):ℂ)=z
  rw [smul_inv_smul]
  exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hz)

/-- Uniform physical curvature transported to ALL genuine SL frames,
with no compactness assumption or actual-waist restriction on ell. -/
theorem actual_frame_curvature_uniform : ∃K:ℝ,0<K ∧ ∀P:SL(2,ℝ),∀ell:ℝ,0<ell→∀z:ℂ,0<z.im→
    |-euclideanLaplacian (fun q => Real.log (frameWeight P ell q)) z/(2*frameWeight P ell z)|≤K := by
  obtain ⟨K,hK,hbound⟩ := physical_collar_normal_curvature_uniform
  refine ⟨K,hK,?_⟩
  intro P ell hell z hz
  obtain ⟨w,hw,hpoint⟩ := frameIsothermal_surjective P ell hell z hz
  have hga := frameIsothermal_analyticAt P ell w hw
  have hgp : 0<(frameIsothermal P ell w).im := by rw [hpoint];exact hz
  have hd : deriv (frameIsothermal P ell) w≠0 := by
    intro hzero
    have h := actual_frame_weight_isothermal P ell hell w hw
    rw [hzero,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] at h
    exact (sq_pos_of_pos (isothermal_inflated_positive collarB ell w.re collarB_positive)).ne' h.symm
  have hstrip : ∀ᶠt:ℂ in 𝓝 w,-(Real.pi/2)<ell*t.re ∧ ell*t.re<Real.pi/2 :=
    ((isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)).inter
      (isOpen_lt (continuous_const.mul Complex.continuous_re) continuous_const)).mem_nhds hw
  have hgerm : (fun t:ℂ => (isothermalInflatedDensity collarB ell t.re)^2) =ᶠ[𝓝 w]
      (fun t => frameWeight P ell (frameIsothermal P ell t)*‖deriv (frameIsothermal P ell) t‖^2) := by
    filter_upwards [hstrip] with t ht
    exact (actual_frame_weight_isothermal P ell hell t ht).symm
  have hcurv := coefficient_curvature_change
    (fun t:ℂ => (isothermalInflatedDensity collarB ell t.re)^2)
    (frameWeight P ell) (frameIsothermal P ell) w hga hd
    ((frameWeight_smoothAt P ell hell _ hgp).of_le (by simp))
    (frameWeight_positive P ell hell _ hgp) hgerm
  rw [hpoint] at hcurv
  rw [←hcurv]
  exact hbound collarB ell collarB_positive hell w hw

/-- Pure unchanged hyperbolic coefficient as an OLD plateau of the
scalar profile. No geometric carrier of this auxiliary ell is asserted. -/
lemma unchanged_frame_weight (P:SL(2,ℝ)) (z:ℂ) : frameWeight P (4*collarB) z=1/z.im^2 := by
  have hell : 0<4*collarB := by positivity [collarB_positive]
  have hf := old_fermi_density_pos (4*collarB) (frameRadial P (UpperHalfPlane.ofComplex z)) hell
  have hold : 3*collarB≤oldFermiDensity (4*collarB) (frameRadial P (UpperHalfPlane.ofComplex z)) := by
    have hh := Real.one_le_cosh (frameRadial P (UpperHalfPlane.ofComplex z))
    unfold oldFermiDensity
    nlinarith [collarB_positive]
  rw [frameWeight,frameFactor,inflated_density_eq_old _ _ collarB_positive hold,div_self hf.ne',one_pow]
end WP.V5.Spectral.ModifiedLocalModels
