import Papers.WP.Proof.Geometry.ActualCylinderWaistCalibration.Coordinates
import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CylinderCompact
open WP.V5.Stage1.CylinderCalibration
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

/-- Genuine global change from horizontal slope/log-height to period/radius.
Both inverse laws and continuity are proved; no desired chart is a field. -/
def radialShear : (ℝ × ℝ)≃ₜ(ℝ × ℝ) where
  toFun p:=(p.2+Real.log (Real.cosh (Real.arsinh p.1)),Real.arsinh p.1)
  invFun q:=(Real.sinh q.2,q.1-Real.log (Real.cosh q.2))
  left_inv p:=by simp [Real.sinh_arsinh]
  right_inv q:=by simp [Real.arsinh_sinh]
  continuous_toFun:=by
    have hr:Continuous (fun p:ℝ × ℝ=>Real.arsinh p.1):=Real.continuous_arsinh.comp continuous_fst
    exact (continuous_snd.add ((Real.continuous_cosh.comp hr).log (fun _=>(Real.cosh_pos _).ne'))).prodMk hr
  continuous_invFun:=by
    exact (Real.continuous_sinh.comp continuous_snd).prodMk
      (continuous_fst.sub ((Real.continuous_cosh.comp continuous_snd).log (fun _=>(Real.cosh_pos _).ne')))

/-- The actual full upper half plane, not merely a local collar chart. -/
def globalCoordinates : ℍ≃ₜℝ × ℝ:=planeCoordinates.trans radialShear

/-- Literal r-coordinate. -/
theorem globalCoordinates_snd (z:ℍ):(globalCoordinates z).2=waistRadius z:=rfl

/-- Literal t-coordinate equals log|z|, with the correct factor one half. -/
theorem globalCoordinates_fst (z:ℍ):(globalCoordinates z).1=waistTime z:=by
  change Real.log z.im+Real.log (Real.cosh (Real.arsinh (z.re/z.im)))=
    Real.log (radiusSq (z:ℂ))/2
  rw [Real.cosh_arsinh]
  have hd:radiusSq (z:ℂ)=z.im^2*(1+(z.re/z.im)^2):=by
    unfold radiusSq
    change z.re^2+z.im^2=_
    field_simp
    ring
  have hp:0<1+(z.re/z.im)^2:=by positivity
  rw [hd,Real.log_mul (pow_ne_zero 2 z.im_ne_zero) hp.ne',Real.log_pow,
    Real.log_sqrt hp.le]
  ring

/-- Explicit inverse: z=exp(t)*(tanh(r)+i/cosh(r)). -/
theorem globalCoordinates_symm_coe (p:ℝ × ℝ):
    ((globalCoordinates.symm p:ℍ):ℂ)=
      (Real.exp p.1*Real.tanh p.2:ℝ) • (1:ℂ)+
      (Real.exp p.1/Real.cosh p.2:ℝ) • Complex.I:=by
  apply Complex.ext
  · change Real.sinh p.2*Real.exp (p.1-Real.log (Real.cosh p.2))=_
    rw [Real.exp_sub,Real.exp_log (Real.cosh_pos _),Real.tanh_eq_sinh_div_cosh]
    simp only [Complex.add_re,Complex.smul_re,Complex.one_re,Complex.I_re,smul_eq_mul,
      mul_one,mul_zero,add_zero]
    ring
  · change Real.exp (p.1-Real.log (Real.cosh p.2))=_
    rw [Real.exp_sub,Real.exp_log (Real.cosh_pos _)]
    simp only [Complex.add_im,Complex.smul_im,Complex.one_im,Complex.I_im,smul_eq_mul,
      mul_one,mul_zero,zero_add]

/-- The original positive diagonal generator shifts ONLY physical time. -/
theorem globalCoordinates_diagonal (L:ℝ) (z:ℍ):
    globalCoordinates (WP.Geometry.HyperbolicModel.Axial.diagonal L • z)=
      ((globalCoordinates z).1+L,(globalCoordinates z).2):=by
  change radialShear (planeCoordinates (WP.Geometry.HyperbolicModel.Axial.diagonal L • z))=_
  rw [planeCoordinates_diagonal]
  apply Prod.ext
  · change (planeCoordinates z).2+L+Real.log (Real.cosh (Real.arsinh (planeCoordinates z).1))=
      ((planeCoordinates z).2+Real.log (Real.cosh (Real.arsinh (planeCoordinates z).1)))+L
    ring
  · rfl

end WP.V5.Stage1.CylinderCompact
