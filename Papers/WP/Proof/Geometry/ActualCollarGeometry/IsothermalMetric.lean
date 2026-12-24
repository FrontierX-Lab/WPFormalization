import Papers.WP.Proof.Geometry.ActualCollarGeometry.IsothermalPoint

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CollarGeometry
open WP.V5.Spectral.CollarInflation WP.V5.Stage1.FermiCollar Set
open scoped UpperHalfPlane MatrixGroups

/-- Actual hyperbolic conformal coefficient in z=t+i*theta. -/
def isothermalOldDensity (ell t:ℝ):ℝ:=ell/Real.cos (ell*t)

def isothermalInflatedDensity (b ell t:ℝ):ℝ:=inflatedDensity b (isothermalOldDensity ell t)

lemma isothermal_old_density_height (ell r:ℝ) (hell:ell≠0):
    isothermalOldDensity ell (isothermalHeight ell r)=oldFermiDensity ell r:=by
  rw [isothermalOldDensity,cos_isothermal_height ell r hell,oldFermiDensity]
  field_simp

lemma isothermal_old_density_radius (ell t:ℝ) (hell:ell≠0)
    (ht:-(Real.pi/2)<ell*t ∧ ell*t<Real.pi/2):
    oldFermiDensity ell (isothermalRadius ell t)=isothermalOldDensity ell t:=by
  rw [←isothermal_old_density_height ell (isothermalRadius ell t) hell,
    isothermal_height_radius ell t hell ht]

lemma isothermal_inflated_density_radius (b ell t:ℝ) (hell:ell≠0)
    (ht:-(Real.pi/2)<ell*t ∧ ell*t<Real.pi/2):
    inflatedFermiDensity b ell (isothermalRadius ell t)=isothermalInflatedDensity b ell t:=by
  unfold inflatedFermiDensity isothermalInflatedDensity
  rw [isothermal_old_density_radius ell t hell ht]

lemma isothermal_old_density_pos (ell t:ℝ) (hell:0<ell)
    (ht:-(Real.pi/2)<ell*t ∧ ell*t<Real.pi/2):0 < isothermalOldDensity ell t:=
  div_pos hell (Real.cos_pos_of_mem_Ioo ht)

lemma rawIsothermalPoint_hasDerivAt (ell:ℝ) (z:ℂ):
    HasDerivAt (rawIsothermalPoint ell)
      (Complex.I*(Complex.exp (-Complex.I*(ell:ℂ)*z)*(-Complex.I*(ell:ℂ)))) z:=by
  have hd:HasDerivAt (fun w:ℂ=>Complex.exp ((-Complex.I*(ell:ℂ))*w))
      (Complex.exp ((-Complex.I*(ell:ℂ))*z)*(-Complex.I*(ell:ℂ))) z:=
    (Complex.hasDerivAt_exp _).comp z (by
      simpa only [mul_one,id_eq] using (hasDerivAt_id z).const_mul (-Complex.I*(ell:ℂ)))
  unfold rawIsothermalPoint
  exact hd.const_mul Complex.I

lemma rawIsothermalPoint_deriv_norm (ell:ℝ) (hell:0<ell) (z:ℂ):
    ‖deriv (rawIsothermalPoint ell) z‖=ell*Real.exp (ell*z.im):=by
  rw [(rawIsothermalPoint_hasDerivAt ell z).deriv]
  simp only [norm_mul,Complex.norm_I,one_mul,norm_neg,Complex.norm_real,
    Real.norm_of_nonneg hell.le,Complex.norm_exp]
  have hre:(-Complex.I*(ell:ℂ)*z).re=ell*z.im:=by simp
  rw [hre,mul_comm]

/-- The actual H2 tangent norm in the positive analytic coordinate.
The hyperbolic imaginary height and both Jacobian powers are retained. -/
theorem actual_isothermal_tangent_norm (ell:ℝ) (hell:0<ell) (z v:ℂ)
    (hz:-(Real.pi/2)<ell*z.re ∧ ell*z.re<Real.pi/2):
    ‖deriv (rawIsothermalPoint ell) z*v‖^2/(rawIsothermalPoint ell z).im^2=
      (isothermalOldDensity ell z.re)^2*‖v‖^2:=by
  have hc:Real.cos (ell*z.re)≠0:=(Real.cos_pos_of_mem_Ioo hz).ne'
  have he:Real.exp (ell*z.im)≠0:=Real.exp_ne_zero _
  rw [norm_mul,rawIsothermalPoint_deriv_norm ell hell z,rawIsothermalPoint_im,isothermalOldDensity]
  field_simp

/-- Literal conformal inflation of this SAME tangent metric is precisely
F^2|dz|^2, where F is the OLD explicit original inflation profile. -/
theorem actual_inflated_isothermal_tangent_norm (b ell:ℝ) (hell:0<ell) (z v:ℂ)
    (hz:-(Real.pi/2)<ell*z.re ∧ ell*z.re<Real.pi/2):
    (isothermalInflatedDensity b ell z.re/isothermalOldDensity ell z.re)^2*
      (‖deriv (rawIsothermalPoint ell) z*v‖^2/(rawIsothermalPoint ell z).im^2)=
      (isothermalInflatedDensity b ell z.re)^2*‖v‖^2:=by
  rw [actual_isothermal_tangent_norm ell hell z v hz]
  have hold:isothermalOldDensity ell z.re≠0:=(isothermal_old_density_pos ell z.re hell hz).ne'
  field_simp

end WP.V5.Spectral.CollarGeometry
