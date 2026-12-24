import Papers.WP.Proof.Topology.Clutching.ComplexRadialHomotopy
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A measured end cylinder has the ordinary punctured-plane topology,
also with a signed original period and an arbitrary cutoff height. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.ComplexPhaseHomotopy WP.CircleLift

private def unitCirclePositiveRayHomeomorph :
    PuncturedComplex ≃ₜ Circle × Ioi (0 : ℝ) where
  toFun z := (radialProjection z, ⟨‖(z : ℂ)‖, norm_pos_iff.mpr z.property⟩)
  invFun p := ⟨((p.2 : ℝ) : ℂ) * (p.1 : ℂ),
    mul_ne_zero (Complex.ofReal_ne_zero.mpr p.2.property.ne') p.1.coe_ne_zero⟩
  left_inv z := by
    apply Subtype.ext
    change (‖(z : ℂ)‖ : ℂ) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = (z : ℂ)
    rw [mul_comm, div_mul_cancel₀]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property)
  right_inv p := by
    have hNorm : ‖((p.2 : ℝ) : ℂ) * (p.1 : ℂ)‖ = (p.2 : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.2.property, p.1.norm_coe,
        mul_one]
    apply Prod.ext
    · apply Circle.ext
      change (((p.2 : ℝ) : ℂ) * (p.1 : ℂ)) /
        (‖((p.2 : ℝ) : ℂ) * (p.1 : ℂ)‖ : ℂ) = (p.1 : ℂ)
      rw [hNorm, mul_comm, mul_div_cancel_right₀]
      exact Complex.ofReal_ne_zero.mpr p.2.property.ne'
    · exact Subtype.ext hNorm
  continuous_toFun :=
    radialProjection.continuous.prodMk (continuous_subtype_val.norm.subtype_mk _)
  continuous_invFun :=
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _

/-- Each genuine period circle times an open physical half-line is
homeomorphic to the punctured plane. -/
def punctured_plane_homeomorph_period_cylinder (q a : ℝ) (hq : q ≠ 0) :
    PuncturedComplex ≃ₜ AddCircle q × Ioi a :=
  unitCirclePositiveRayHomeomorph.trans ((AddCircle.homeomorphCircle hq).symm.prodCongr
    ((Homeomorph.addLeft a).subtype (fun x => by
      change (0 : ℝ) < x ↔ a < a + x
      constructor <;> intro hx <;> linarith)))

end WP.V5.Spectral.SchulzeExact
