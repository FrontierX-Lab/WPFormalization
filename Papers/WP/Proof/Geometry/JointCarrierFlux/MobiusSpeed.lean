import Papers.WP.Proof.Geometry.JointCarrierFlux.CartesianFlux
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.JointCarrierFlux

/-- The actual Mobius real derivative preserves the Poincare tangent norm,
with the original image height. This is an algebraic identity from Mathlib. -/
theorem mobius_poincare_speed (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val)
    (z : ℍ) (v : ℂ) :
    ‖UpperHalfPlane.smulFDeriv g (z : ℂ) v‖/(g • z).im = ‖v‖/z.im := by
  have hgval : 0 < g.val.det := hg
  have hden : ‖UpperHalfPlane.denom g z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (UpperHalfPlane.denom_ne_zero g z)
  have he : UpperHalfPlane.smulFDeriv g (z : ℂ) v =
      ((g.det.val : ℂ)/UpperHalfPlane.denom g z^2)*v := by
    simp [UpperHalfPlane.smulFDeriv,UpperHalfPlane.σ,hgval,mul_comm]
  rw [he,norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hg,z.im_smul_eq_div_normSq g,abs_of_pos hg,Complex.normSq_eq_norm_sq]
  field_simp [hden,z.im_ne_zero,hg.ne']

/-- The Busemann covector after the original Mobius action is bounded by
the original tangent norm; orientation and image height are retained. -/
theorem mobius_horizontal_flux_abs_le_speed (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val)
    (z : ℍ) (v : ℂ) :
    |(UpperHalfPlane.smulFDeriv g (z : ℂ) v).re/(g • z).im| ≤ ‖v‖/z.im := by
  exact (horizontal_flux_abs_le_speed _ (g • z).im_pos _).trans_eq
    (mobius_poincare_speed g hg z v)

end WP.V5.Stage1.JointCarrierFlux
