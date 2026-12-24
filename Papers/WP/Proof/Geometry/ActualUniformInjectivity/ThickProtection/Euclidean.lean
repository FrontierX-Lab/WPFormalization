import Papers.WP.Proof.Geometry.ActualUniformInjectivity.ThickProtection.Frames

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivity
open Set Metric
open scoped UpperHalfPlane MatrixGroups

/-- A genuine relative Euclidean disk about an actual H2 point remains
in H2, with a uniform hyperbolic-distance estimate. -/
theorem relative_disk_hyperbolic_bound (x : ℍ) (a : ℝ) (ha : 0≤a) (haq : a≤1/4)
    (z : ℂ) (hz : ‖z-(x:ℂ)‖≤a*x.im) :
    0<z.im ∧ x.im/2≤z.im ∧ z.im≤2*x.im ∧
      dist x (UpperHalfPlane.ofComplex z)≤2*a := by
  have hi : |z.im-x.im|≤a*x.im := (Complex.abs_im_le_norm (z-(x:ℂ))).trans hz
  have hil := abs_le.mp hi
  have him : 0<z.im := by nlinarith [x.im_pos]
  have hlo : x.im/2≤z.im := by nlinarith [x.im_pos]
  have hup : z.im≤2*x.im := by nlinarith [x.im_pos]
  refine ⟨him,hlo,hup,?_⟩
  let w := UpperHalfPlane.ofComplex z
  have hw : (w:ℂ)=z := congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos him)
  have hwi : w.im=z.im := congrArg Complex.im hw
  have hsqrt : x.im/2≤Real.sqrt (x.im*w.im) := by
    apply (Real.le_sqrt (by positivity : 0≤x.im/2) (mul_nonneg x.im_pos.le w.im_pos.le)).mpr
    rw [hwi]
    nlinarith [x.im_pos]
  have hden : 0<2*Real.sqrt (x.im*w.im) := by positivity [x.im_pos,w.im_pos]
  have hratio : dist (x:ℂ) (w:ℂ)/(2*Real.sqrt (x.im*w.im))≤a := by
    apply (div_le_iff₀ hden).mpr
    rw [hw,dist_comm,dist_eq_norm]
    have hmul := mul_le_mul_of_nonneg_left hsqrt ha
    nlinarith
  have hasinh : Real.arsinh (dist (x:ℂ) (w:ℂ)/(2*Real.sqrt (x.im*w.im)))≤a := by
    apply Real.sinh_le_sinh.mp
    rw [Real.sinh_arsinh]
    exact hratio.trans (Real.self_le_sinh_iff.mpr ha)
  rw [UpperHalfPlane.dist_eq]
  linarith
end WP.V5.Spectral.UniformInjectivity
