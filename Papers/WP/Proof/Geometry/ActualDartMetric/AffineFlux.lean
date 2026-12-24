import Papers.WP.Proof.Geometry.ActualDartMetric.Conjugation
import Papers.WP.Proof.Geometry.JointCarrierFlux.AxisSpeed

noncomputable section
set_option autoImplicit false
universe u
open Set MeasureTheory
open scoped UpperHalfPlane ContDiff Interval
namespace WP.V5.Stage1.DartMetric
open WP.External.HyperbolicPacking WP.V5.Stage1.JointCarrierFlux

/-- A literal affine reparametrization of an original primitive axis. -/
def affineAxis (S : QuotientSurface.{u}) (a : PrimitiveAxis S.Γ S.domain)
    (p v : ℝ) (t : ℝ) : ℍ := a.axis (p+v*t)

/-- Both orientations and degenerate slopes are handled with the exact
physical absolute speed; no metric property is supplied as a new field. -/
theorem affineAxis_smooth_speed (S : QuotientSurface.{u})
    (a : PrimitiveAxis S.Γ S.domain) (p v : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => (affineAxis S a p v t : ℂ)) ∧
      ∀ t : ℝ, ‖deriv (fun t : ℝ => (affineAxis S a p v t : ℂ)) t‖/
        (affineAxis S a p v t).im=|v| := by
  obtain ⟨hs,hu⟩:=actual_primitive_axis_smooth_unit_speed S a
  have hcomp : ContDiff ℝ ∞ (fun t : ℝ => p+v*t) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  constructor
  · exact hs.comp hcomp
  · intro t
    have hf : DifferentiableAt ℝ (fun t : ℝ => (a.axis t : ℂ)) (p+v*t) :=
      hs.differentiable (by norm_num) |>.differentiableAt
    have hv : HasDerivAt (fun t : ℝ => p+v*t) v t := by
      simpa only [Function.id_def,mul_one] using ((hasDerivAt_id t).const_mul v).const_add p
    have hd:=hf.hasDerivAt.scomp t hv
    change ‖deriv ((fun t : ℝ => (a.axis t : ℂ)) ∘ (fun t : ℝ => p+v*t)) t‖ /
      (a.axis (p+v*t)).im=|v|
    rw [hd.deriv,norm_smul,Real.norm_eq_abs,mul_div_assoc,hu,mul_one]

/-- Genuine line flux along the normalized original interval, without any
face area premise. This is the fixed actual form dx/y. -/
theorem affineAxis_horizontal_flux (S : QuotientSurface.{u})
    (a : PrimitiveAxis S.Γ S.domain) (p v : ℝ) :
    |∫ t in (0 : ℝ)..1,
      (deriv (fun u : ℝ => (affineAxis S a p v u : ℂ)) t).re /
        (affineAxis S a p v t).im| ≤ |v| := by
  obtain ⟨hs,hu⟩:=affineAxis_smooth_speed S a p v
  have hc : ContDiff ℝ 1 (fun t : ℝ => (affineAxis S a p v t : ℂ)) :=
    hs.of_le (by norm_num)
  have hb:=horizontal_line_integral_abs_le_speed_integral _ hc 0 1 (by norm_num)
    (fun t _ => (affineAxis S a p v t).im_pos)
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, ‖deriv (fun u : ℝ => (affineAxis S a p v u : ℂ)) t‖ /
        (affineAxis S a p v t).im := hb
    _ = ∫ _t in (0 : ℝ)..1, |v| := intervalIntegral.integral_congr (fun t _ => hu t)
    _ = |v| := by simp

end WP.V5.Stage1.DartMetric
