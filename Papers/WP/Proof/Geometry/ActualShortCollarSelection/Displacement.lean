import Papers.WP.Proof.Geometry.ActualShortCollarSelection.Constants
import Papers.WP.Proof.Geometry.HyperbolicDisplacementCoordinates
import Papers.WP.Proof.Geometry.ActualCollarInflation.Actual

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ShortCollarSelection
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Spectral.CollarInflation WP.V5.Stage1.FermiCollar Set Metric
open scoped UpperHalfPlane MatrixGroups

lemma fermi_diagonal_cosh_displacement (ell r s:ℝ):
    Real.cosh (dist (fermiPoint r s) (diagonal ell • fermiPoint r s))=
      1+2*(Real.sinh (ell/2))^2*(Real.cosh r)^2:=by
  rw [cosh_diagonal_displacement,fermiPoint_slope]
  have hdouble:Real.cosh ell=1+2*(Real.sinh (ell/2))^2:=by
    have h:=Real.cosh_two_mul (ell/2)
    rw [show 2*(ell/2)=ell by ring] at h
    nlinarith [Real.cosh_sq_sub_sinh_sq (ell/2)]
  rw [hdouble]
  nlinarith [Real.cosh_sq_sub_sinh_sq r]

/-- The ENTIRE closed six-b buffer consists of genuine half-unit small
movers. This is derived from its actual physical circumference. -/
theorem fermi_buffer_small_displacement (ell r s:ℝ) (hell:0<ell) (hsmall:ell≤1/2)
    (hbuffer:oldFermiDensity ell r≤6*collarB):
    dist (fermiPoint r s) (diagonal ell • fermiPoint r s)<1/2:=by
  have hratio:=sinh_half_le_length hell hsmall
  have hnon:0≤Real.sinh (ell/2):=(Real.sinh_pos_iff.mpr (half_pos hell)).le
  have hmul:Real.sinh (ell/2)*Real.cosh r≤6*collarB:=
    (mul_le_mul_of_nonneg_right hratio (Real.cosh_pos r).le).trans hbuffer
  have hlt:Real.sinh (ell/2)*Real.cosh r<Real.sinh (1/4):=
    hmul.trans_lt collar_buffer_small
  have hpos:0≤Real.sinh (ell/2)*Real.cosh r:=mul_nonneg hnon (Real.cosh_pos r).le
  have hs:0<Real.sinh (1/4):=Real.sinh_pos_iff.mpr (by norm_num)
  have hsq:(Real.sinh (ell/2)*Real.cosh r)^2<(Real.sinh (1/4))^2:=
    (sq_lt_sq₀ hpos hs.le).mpr hlt
  have hdouble:Real.cosh (1/2:ℝ)=1+2*(Real.sinh (1/4))^2:=by
    have h:=Real.cosh_two_mul (1/4:ℝ)
    norm_num at h
    nlinarith [Real.cosh_sq_sub_sinh_sq (1/4:ℝ)]
  have hh:Real.cosh (dist (fermiPoint r s) (diagonal ell • fermiPoint r s))<Real.cosh (1/2):=by
    rw [fermi_diagonal_cosh_displacement,hdouble]
    nlinarith
  have hd:=Real.cosh_lt_cosh.mp hh
  simpa only [abs_of_nonneg dist_nonneg,abs_of_pos (by norm_num:(0:ℝ)<1/2)] using hd

lemma hyperbolic_buffer_small_displacement (A:SL(2,ℝ))
    (hA:2< |Matrix.trace A.val|) (r s:ℝ)
    (hsmall:translationLength A≤1/2)
    (hbuffer:oldFermiDensity (translationLength A) r≤6*collarB):
    dist ((conjugator A hA) • fermiPoint r s)
      (A • ((conjugator A hA) • fermiPoint r s))<1/2:=by
  rw [displacement_via_conjugator A hA]
  simp only [inv_smul_smul]
  rw [←translationLength_eq_traceLength A hA]
  exact fermi_buffer_small_displacement _ r s (translationLength_pos A hA) hsmall hbuffer

/-- The same genuine six-b buffer is inside the true standard collar;
its width is not inserted as a chosen injectivity field. -/
lemma buffer_inside_standard_width (ell r:ℝ) (hell:0<ell) (hsmall:ell≤1/2)
    (hbuffer:oldFermiDensity ell r≤6*collarB):
    r∈Ioo (-Real.arsinh (1/Real.sinh (ell/2))) (Real.arsinh (1/Real.sinh (ell/2))):=by
  have hs:0<Real.sinh (ell/2):=Real.sinh_pos_iff.mpr (half_pos hell)
  have hratio:=sinh_half_le_length hell hsmall
  have hsc:|Real.sinh r|≤Real.cosh r:=by
    have hc:=Real.cosh_pos r
    nlinarith [Real.cosh_sq_sub_sinh_sq r,sq_abs (Real.sinh r),abs_nonneg (Real.sinh r)]
  have hprod:Real.sinh (ell/2)*|Real.sinh r|<1:=
    ((mul_le_mul_of_nonneg_left hsc hs.le).trans
      ((mul_le_mul_of_nonneg_right hratio (Real.cosh_pos r).le).trans hbuffer)).trans_lt collar_buffer_lt_one
  have hlt:Real.sinh |r|<1/Real.sinh (ell/2):=by
    rw [←Real.abs_sinh]
    exact (lt_div_iff₀ hs).mpr (by nlinarith [hprod])
  have hr:|r|<Real.arsinh (1/Real.sinh (ell/2)):=
    Real.sinh_lt_sinh.mp (by rwa [Real.sinh_arsinh])
  exact abs_lt.mp hr
end WP.V5.Spectral.ShortCollarSelection
