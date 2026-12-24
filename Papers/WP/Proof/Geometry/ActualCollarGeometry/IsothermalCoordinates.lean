import Papers.WP.Proof.Geometry.ActualCollarInflation.Density
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CollarGeometry
open WP.V5.Spectral.CollarInflation Set

/-- The genuine transverse isothermal coordinate of the original
period-one Fermi cylinder. Its positive complex coordinate is t+i*theta. -/
def isothermalHeight (ell r:ℝ):ℝ:=Real.arctan (Real.sinh r)/ell

def isothermalRadius (ell t:ℝ):ℝ:=Real.arsinh (Real.tan (ell*t))

lemma isothermal_height_scale (ell r:ℝ) (hell:ell≠0):
    ell*isothermalHeight ell r=Real.arctan (Real.sinh r):=by
  unfold isothermalHeight
  field_simp

theorem isothermal_height_hasDerivAt (ell r:ℝ) (hell:ell≠0):
    HasDerivAt (isothermalHeight ell) (1/(ell*Real.cosh r)) r:=by
  have hd:=((Real.hasDerivAt_arctan (Real.sinh r)).comp r (Real.hasDerivAt_sinh r)).div_const ell
  have hsq:1+(Real.sinh r)^2=(Real.cosh r)^2:=by
    nlinarith [Real.cosh_sq_sub_sinh_sq r]
  have hc:Real.cosh r≠0:=(Real.cosh_pos r).ne'
  have hval:1/(1+(Real.sinh r)^2)*Real.cosh r/ell=1/(ell*Real.cosh r):=by
    rw [hsq]
    field_simp
  rw [hval] at hd
  unfold isothermalHeight
  exact hd

lemma isothermal_height_range (ell r:ℝ) (hell:ell≠0):
    -(Real.pi/2)<ell*isothermalHeight ell r ∧ ell*isothermalHeight ell r<Real.pi/2:=by
  rw [isothermal_height_scale ell r hell]
  exact Real.arctan_mem_Ioo _

theorem isothermal_radius_height (ell r:ℝ) (hell:ell≠0):
    isothermalRadius ell (isothermalHeight ell r)=r:=by
  rw [isothermalRadius,isothermal_height_scale ell r hell,Real.tan_arctan,Real.arsinh_sinh]

theorem isothermal_height_radius (ell t:ℝ) (hell:ell≠0)
    (ht:-(Real.pi/2)<ell*t ∧ ell*t<Real.pi/2):
    isothermalHeight ell (isothermalRadius ell t)=t:=by
  rw [isothermalHeight,isothermalRadius,Real.sinh_arsinh,Real.arctan_tan ht.1 ht.2]
  field_simp

lemma cos_isothermal_height (ell r:ℝ) (hell:ell≠0):
    Real.cos (ell*isothermalHeight ell r)=1/Real.cosh r:=by
  rw [isothermal_height_scale ell r hell,Real.cos_arctan]
  have hsq:1+(Real.sinh r)^2=(Real.cosh r)^2:=by nlinarith [Real.cosh_sq_sub_sinh_sq r]
  rw [hsq,Real.sqrt_sq_eq_abs,abs_of_pos (Real.cosh_pos r)]

lemma sin_isothermal_height (ell r:ℝ) (hell:ell≠0):
    Real.sin (ell*isothermalHeight ell r)=Real.sinh r/Real.cosh r:=by
  rw [isothermal_height_scale ell r hell,Real.sin_arctan]
  have hsq:1+(Real.sinh r)^2=(Real.cosh r)^2:=by nlinarith [Real.cosh_sq_sub_sinh_sq r]
  rw [hsq,Real.sqrt_sq_eq_abs,abs_of_pos (Real.cosh_pos r)]

end WP.V5.Spectral.CollarGeometry
