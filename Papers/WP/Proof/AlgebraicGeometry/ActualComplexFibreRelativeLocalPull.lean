import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeHessian

/-! Pull back local Hessians across different ambient models. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {J : E →L[ℝ] E} {I : W →L[ℝ] W} {p : E} {F : E → W}
    {f : E → ℝ} {g : W → ℝ}

theorem local_dc (h : f =ᶠ[𝓝 p] g ∘ F) (hg : DifferentiableAt ℝ g (F p))
    (hd : DifferentiableAt ℝ F p) (hc : ∀ v, fderiv ℝ F p (J v) = I (fderiv ℝ F p v)) :
    dc J f p = (dc I g (F p)).compContinuousLinearMap (fderiv ℝ F p) := by
  ext v
  rw [dc_apply,h.fderiv_eq,fderiv_comp p hg hd,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,dc_apply,
    ContinuousLinearMap.comp_apply,hc]
  rfl

theorem local_pull (h : f =ᶠ[𝓝 p] g ∘ F) (hf : ContDiffAt ℝ ∞ f p)
    (hg : ∀ᶠ z in 𝓝 (F p), ContDiffAt ℝ ∞ g z)
    (hd : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ F y)
    (hc : ∀ᶠ y in 𝓝 p, ∀ v, fderiv ℝ F y (J v) = I (fderiv ℝ F y v))
    (u v : E) : hessian J f u v p = hessian I g (fderiv ℝ F p u) (fderiv ℝ F p v) (F p) := by
  have he : dc J f =ᶠ[𝓝 p] fun y =>
      (dc I g (F y)).compContinuousLinearMap (fderiv ℝ F y) := by
    filter_upwards [h.eventually_nhds,hd.self_of_nhds.continuousAt.tendsto.eventually hg,hd,hc]
      with y hy hgy hdy hcy
    exact local_dc hy (hgy.differentiableAt (by simp)) (hdy.differentiableAt (by simp)) hcy
  refine (dc_two J hf u v).symm.trans (Eq.trans ?_
    (dc_two I hg.self_of_nhds (fderiv ℝ F p u) (fderiv ℝ F p v)))
  rw [he.extDeriv_eq,
    extDeriv_pullback ((dc_smooth I hg.self_of_nhds).differentiableAt (by simp))
      hd.self_of_nhds (by simp), ContinuousAlternatingMap.compContinuousLinearMap_apply,
    show fderiv ℝ F p ∘ ![u, v] = ![fderiv ℝ F p u, fderiv ℝ F p v] by
      funext i
      fin_cases i <;> rfl]
end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
