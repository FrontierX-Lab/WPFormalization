import Papers.WP.Proof.Geometry.ActualModifiedLocalModels.Germs

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ModifiedLocalModels
open WP.V5.Spectral.RelativeCollar WP.V5.Spectral.ShortCollarSelection
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.CollarGeometry
open WP.V5.Spectral.CollarInflation WP.V5.Spectral.FilledCurvature
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar Set Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology Manifold ContDiff

/-- Actual H2 coefficient of the original inflation in a genuine axis
frame; it is a scalar local model, not a second metric or source record. -/
def frameWeight (P:SL(2,ℝ)) (ell:ℝ) (z:ℂ) : ℝ := frameFactor P ell (UpperHalfPlane.ofComplex z)/z.im^2

def frameIsothermal (P:SL(2,ℝ)) (ell:ℝ) (z:ℂ) : ℂ := mobiusComplex P (rawIsothermalPoint ell z)

lemma frameWeight_positive (P:SL(2,ℝ)) (ell:ℝ) (hell:0<ell) (z:ℂ) (hz:0<z.im) :
    0<frameWeight P ell z := by
  have hf := old_fermi_density_pos ell (frameRadial P (UpperHalfPlane.ofComplex z)) hell
  have hF : 0 < inflatedDensity collarB (oldFermiDensity ell (frameRadial P (UpperHalfPlane.ofComplex z))) :=
    mul_pos collarB_positive (profile_positive _)
  exact div_pos (sq_pos_of_pos (div_pos hF hf)) (sq_pos_of_pos hz)

lemma frameWeight_smoothAt (P:SL(2,ℝ)) (ell:ℝ) (hell:0<ell) (z:ℂ) (hz:0<z.im) :
    ContDiffAt ℝ (⊤:ℕ∞) (frameWeight P ell) z := by
  have hu := (WP.Geometry.HyperbolicCusps.real_contMDiffAt_of_complex
    (UpperHalfPlane.contMDiffAt_ofComplex hz)).of_le (show (⊤:ℕ∞)≤(ω:ℕ∞ω) by simp)
  have hF := (frameFactor_smooth P ell hell (UpperHalfPlane.ofComplex z)).comp z hu
  exact hF.contDiffAt.div (Complex.imCLM.contDiff.contDiffAt.pow 2) (pow_ne_zero _ hz.ne')

lemma frameRadial_isothermal (P:SL(2,ℝ)) (ell:ℝ) (z:ℂ)
    (hz:-(Real.pi/2)<ell*z.re ∧ ell*z.re<Real.pi/2) :
    frameRadial P (P • UpperHalfPlane.ofComplex (rawIsothermalPoint ell z)) =
      isothermalRadius ell z.re := by
  rw [frameRadial,inv_smul_smul]
  have hpos := rawIsothermalPoint_im_pos ell z hz
  have hcoe : (UpperHalfPlane.ofComplex (rawIsothermalPoint ell z):ℂ)=rawIsothermalPoint ell z :=
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hpos)
  have hp := rawIsothermalPoint_parts ell z.re z.im
  rw [Complex.re_add_im] at hp
  change Real.arsinh ((UpperHalfPlane.ofComplex (rawIsothermalPoint ell z)).re /
    (UpperHalfPlane.ofComplex (rawIsothermalPoint ell z)).im) = _
  rw [show (UpperHalfPlane.ofComplex (rawIsothermalPoint ell z)).re=(rawIsothermalPoint ell z).re from congrArg Complex.re hcoe,
    show (UpperHalfPlane.ofComplex (rawIsothermalPoint ell z)).im=(rawIsothermalPoint ell z).im from congrArg Complex.im hcoe,
    hp.1,hp.2,isothermalRadius,Real.tan_eq_sin_div_cos]
  congr 1
  field_simp [Real.exp_ne_zero _]

lemma frameIsothermal_analyticAt (P:SL(2,ℝ)) (ell:ℝ) (z:ℂ)
    (hz:-(Real.pi/2)<ell*z.re ∧ ell*z.re<Real.pi/2) : AnalyticAt ℂ (frameIsothermal P ell) z := by
  have hpos := rawIsothermalPoint_im_pos ell z hz
  have hcoe : (UpperHalfPlane.ofComplex (rawIsothermalPoint ell z):ℂ)=rawIsothermalPoint ell z :=
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hpos)
  have hM := UpperHalfPlane.analyticAt_smul
    (g:=Matrix.SpecialLinearGroup.mapGL ℝ P) (by simp) (UpperHalfPlane.ofComplex (rawIsothermalPoint ell z))
  change AnalyticAt ℂ (mobiusComplex P) (UpperHalfPlane.ofComplex (rawIsothermalPoint ell z):ℂ) at hM
  rw [hcoe] at hM
  exact hM.comp (rawIsothermalPoint_analyticAt ell z)

/-- Exact SAME full coefficient in the actual positive physical chart.
All original SL, imaginary-height and complex-Jacobian factors cancel
by their already proved actual formulas. -/
theorem actual_frame_weight_isothermal (P:SL(2,ℝ)) (ell:ℝ) (hell:0<ell) (z:ℂ)
    (hz:-(Real.pi/2)<ell*z.re ∧ ell*z.re<Real.pi/2) :
    frameWeight P ell (frameIsothermal P ell z)*‖deriv (frameIsothermal P ell) z‖^2 =
      (isothermalInflatedDensity collarB ell z.re)^2 := by
  let x := UpperHalfPlane.ofComplex (rawIsothermalPoint ell z)
  have hpos := rawIsothermalPoint_im_pos ell z hz
  have hcoe : (x:ℂ)=rawIsothermalPoint ell z :=
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hpos)
  have hM := UpperHalfPlane.analyticAt_smul (g:=Matrix.SpecialLinearGroup.mapGL ℝ P) (by simp) x
  change AnalyticAt ℂ (mobiusComplex P) (x:ℂ) at hM
  rw [hcoe] at hM
  have hd : deriv (frameIsothermal P ell) z =
      deriv (mobiusComplex P) (rawIsothermalPoint ell z)*deriv (rawIsothermalPoint ell) z :=
    deriv_comp z hM.differentiableAt (rawIsothermalPoint_analyticAt ell z).differentiableAt
  have hmetric : (1/(frameIsothermal P ell z).im^2)*‖deriv (frameIsothermal P ell) z‖^2 =
      (isothermalOldDensity ell z.re)^2 := by
    have hm := mobius_hyperbolic_weight P x
    rw [hcoe] at hm
    have hr := actual_isothermal_tangent_norm ell hell z 1 hz
    simp only [mul_one,norm_one,one_pow] at hr
    rw [hd,norm_mul,mul_pow]
    calc
      _ = ((1/(P • x).im^2)*‖deriv (mobiusComplex P) (rawIsothermalPoint ell z)‖^2)*
          ‖deriv (rawIsothermalPoint ell) z‖^2 := by
        change (1/(P • x).im^2)*(_*_) = _
        ring
      _ = (1/x.im^2)*‖deriv (rawIsothermalPoint ell) z‖^2 := by rw [←hm]
      _ = _ := by
        have hi : x.im=(rawIsothermalPoint ell z).im := congrArg Complex.im hcoe
        rw [hi]
        simpa only [div_eq_mul_inv,mul_comm,one_mul] using hr
  have hfactor : frameFactor P ell (UpperHalfPlane.ofComplex (frameIsothermal P ell z)) =
      (isothermalInflatedDensity collarB ell z.re/isothermalOldDensity ell z.re)^2 := by
    have hP : UpperHalfPlane.ofComplex (frameIsothermal P ell z) = P • x := UpperHalfPlane.ofComplex_apply _
    rw [hP,frameFactor,frameRadial_isothermal P ell z hz,isothermal_old_density_radius ell z.re hell.ne' hz]
    rfl
  rw [frameWeight,hfactor]
  calc
    _ = (isothermalInflatedDensity collarB ell z.re/isothermalOldDensity ell z.re)^2*
      ((1/(frameIsothermal P ell z).im^2)*‖deriv (frameIsothermal P ell) z‖^2) := by ring
    _ = _ := by
      rw [hmetric]
      field_simp [(isothermal_old_density_pos ell z.re hell hz).ne']
end WP.V5.Spectral.ModifiedLocalModels
