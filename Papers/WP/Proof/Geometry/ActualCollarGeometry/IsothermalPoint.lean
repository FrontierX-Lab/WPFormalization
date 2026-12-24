import Papers.WP.Proof.Geometry.ActualCollarGeometry.IsothermalCoordinates
import Papers.WP.Proof.Geometry.ActualFermiCollar.ActualFermiCoordinates
import Papers.WP.Proof.Geometry.HyperbolicSmooth

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CollarGeometry
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar Set
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff

/-- Positive holomorphic orientation of the ORIGINAL Fermi collar is
z=t+i*theta. The opposite order theta+i*t would be antiholomorphic. -/
def rawIsothermalPoint (ell:ℝ) (z:ℂ):ℂ:=
  Complex.I*Complex.exp (-Complex.I*(ell:ℂ)*z)

lemma rawIsothermalPoint_parts (ell t theta:ℝ):
    (rawIsothermalPoint ell ((t:ℂ)+(theta:ℂ)*Complex.I)).re=
      Real.exp (ell*theta)*Real.sin (ell*t) ∧
    (rawIsothermalPoint ell ((t:ℂ)+(theta:ℂ)*Complex.I)).im=
      Real.exp (ell*theta)*Real.cos (ell*t):=by
  have harg:-Complex.I*(ell:ℂ)*((t:ℂ)+(theta:ℂ)*Complex.I)=
      ((ell*theta:ℝ):ℂ)+((-ell*t:ℝ):ℂ)*Complex.I:=by
    apply Complex.ext <;> simp
  unfold rawIsothermalPoint
  rw [harg]
  constructor <;> simp [Complex.exp_re,Complex.exp_im]

/-- Literal original actual H2 point, all physical longitudinal values.
This proves the orientation rather than selecting it by convention. -/
theorem actual_fermi_point_isothermal (ell r theta:ℝ) (hell:ell≠0):
    (fermiPoint r (ell*theta):ℂ)=
      rawIsothermalPoint ell ((isothermalHeight ell r:ℂ)+(theta:ℂ)*Complex.I):=by
  have hp:=rawIsothermalPoint_parts ell (isothermalHeight ell r) theta
  apply Complex.ext
  · rw [hp.1,sin_isothermal_height ell r hell]
    change Real.exp (ell*theta)*Real.sinh r/Real.cosh r=_
    ring
  · rw [hp.2,cos_isothermal_height ell r hell]
    change Real.exp (ell*theta)/Real.cosh r=_
    ring

lemma rawIsothermalPoint_im (ell:ℝ) (z:ℂ):
    (rawIsothermalPoint ell z).im=Real.exp (ell*z.im)*Real.cos (ell*z.re):=by
  simpa only [Complex.re_add_im] using (rawIsothermalPoint_parts ell z.re z.im).2

lemma rawIsothermalPoint_im_pos (ell:ℝ) (z:ℂ)
    (hz:-(Real.pi/2)<ell*z.re ∧ ell*z.re<Real.pi/2):
    0<(rawIsothermalPoint ell z).im:=by
  rw [rawIsothermalPoint_im]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hz)

lemma rawIsothermalPoint_analyticAt (ell:ℝ) (z:ℂ):
    AnalyticAt ℂ (rawIsothermalPoint ell) z:=by
  unfold rawIsothermalPoint
  exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp)

/-- The genuine chart point on the original quotient, through its same
positive SL axis frame. Outside the open strip only the old totalized
ofComplex is used; analytic claims remain on their correct domain. -/
def isothermalSurfacePoint (Γ:Subgroup SL(2,ℝ)) (P:SL(2,ℝ)) (ell:ℝ) (z:ℂ):
    OrbitSurface Γ:=OrbitSurface.projection Γ (P • UpperHalfPlane.ofComplex (rawIsothermalPoint ell z))

theorem actual_isothermal_surface_analytic (Γ:Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (P:SL(2,ℝ)) (ell:ℝ) (z:ℂ)
    (hz:-(Real.pi/2)<ell*z.re ∧ ell*z.re<Real.pi/2):
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (isothermalSurfacePoint Γ P ell) z:=by
  have hraw:ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (rawIsothermalPoint ell) z:=
    (rawIsothermalPoint_analyticAt ell z).contDiffAt.contMDiffAt
  have hH:ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (fun w:ℂ=>UpperHalfPlane.ofComplex (rawIsothermalPoint ell w)) z:=
    (UpperHalfPlane.contMDiffAt_ofComplex (rawIsothermalPoint_im_pos ell z hz)).comp z hraw
  have hP:ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun u:ℍ=>P • u):=
    UpperHalfPlane.contMDiff_smul (g:=Matrix.SpecialLinearGroup.mapGL ℝ P) (by simp)
  exact (OrbitSurface.analytic_projection Γ _).comp z ((hP _).comp z hH)

end WP.V5.Spectral.CollarGeometry
