import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneCancellation

/-! Stokes on a complex curve using a finite smooth partition of unity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
namespace FibreIntegral
namespace Plane


variable {ι : Type} [Fintype ι]


def curl (a : ℂ → ℂ →L[ℝ] ℝ) (z : ℂ) :=
  dir 1 (fun y => a y Complex.I) z - dir Complex.I (fun y => a y 1) z

theorem weighted_dir {f g : ℂ → ℝ} (hf : Test f) (hg : ContDiff ℝ ∞ g) (v : ℂ) :
    Integrable (fun z => f z * dir v g z) ∧ Integrable (fun z => dir v f z * g z) ∧
      (∫ z, f z * dir v g z) = -∫ z, dir v f z * g z := by
  have h₁ : Integrable (fun z => f z * dir v g z) :=
    (hf.smooth.mul (smooth_dir hg v)).continuous.integrable_of_hasCompactSupport
      (hf.compact.mul_right (f' := dir v g))
  have h₂ : Integrable (fun z => dir v f z * g z) :=
    ((smooth_dir hf.smooth v).mul hg).continuous.integrable_of_hasCompactSupport
      ((hf.compact.fderiv_apply ℝ v).mul_right (f' := g))
  exact ⟨h₁,h₂,integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₂ h₁
    ((hf.smooth.mul hg).continuous.integrable_of_hasCompactSupport
      (hf.compact.mul_right (f' := g)))
      (fun x _ => hf.smooth.differentiable (by simp) x)
      (fun x _ => hg.differentiable (by simp) x)⟩

theorem integrate_curl {f : ℂ → ℝ} (hf : Test f)
    {a : ℂ → ℂ →L[ℝ] ℝ} (ha : ContDiff ℝ ∞ a) :
    (∫ z, f z * curl a z) = -∫ z, exterior f a z := by
  have he (v : ℂ) : ContDiff ℝ ∞ (fun y => a y v) := ha.clm_apply contDiff_const
  obtain ⟨hi,hi',h₁⟩ := weighted_dir hf (he Complex.I) 1
  obtain ⟨hj,hj',h₂⟩ := weighted_dir hf (he 1) Complex.I
  simp only [curl,exterior,mul_sub]
  rw [integral_sub hi hj,integral_sub hi' hj',h₁,h₂]
  ring

theorem Cover.stokes (C : Cover ι) (a : Differential C) :
    C.integral (fun i => curl (a.val i)) = 0 := by
  have he (i : ι) := integrate_curl (f := C.weight i i)
    ⟨C.smooth i i,C.compact i⟩ (a.smooth i)
  unfold integral
  simp_rw [he]
  rw [Finset.sum_neg_distrib,C.cancel_form,neg_zero]

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
