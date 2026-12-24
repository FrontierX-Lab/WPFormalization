import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreIntegralWedge

/-! The scalar Hessian is natural under any change of complex coordinates. -/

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

variable {J : E →L[ℝ] E} {p : E} {F : E → E} {f g : E → ℝ}

theorem pull_dc (h : f =ᶠ[𝓝 p] g ∘ F) (hg : ContDiff ℝ ∞ g)
    (hd : DifferentiableAt ℝ F p) (hc : ∀ v, fderiv ℝ F p (J v) = J (fderiv ℝ F p v)) :
    dc J f p = (dc J g (F p)).compContinuousLinearMap (fderiv ℝ F p) := by
  ext v
  rw [dc_apply, h.fderiv_eq, fderiv_comp p (hg.differentiable (by simp) _) hd,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, dc_apply,
    ContinuousLinearMap.comp_apply, hc]
  rfl

theorem pull (h : f =ᶠ[𝓝 p] g ∘ F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hd : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ F y)
    (hc : ∀ᶠ y in 𝓝 p, ∀ v, fderiv ℝ F y (J v) = J (fderiv ℝ F y v))
    (u v : E) : hessian J f u v p = hessian J g (fderiv ℝ F p u) (fderiv ℝ F p v) (F p) := by
  have he : dc J f =ᶠ[𝓝 p] fun y =>
      (dc J g (F y)).compContinuousLinearMap (fderiv ℝ F y) := by
    filter_upwards [eventually_eventually_nhds.mpr h, hd, hc] with y hy hdy hcy
    exact pull_dc hy hg (hdy.differentiableAt (by simp)) hcy
  rw [← read_hessian J hf, ← read_hessian J hg, coefficients, he.extDeriv_eq,
    extDeriv_pullback ((dc_smooth J hg.contDiffAt).differentiableAt (by simp))
      hd.self_of_nhds (by simp), ContinuousAlternatingMap.compContinuousLinearMap_apply,
    show fderiv ℝ F p ∘ ![u, v] = ![fderiv ℝ F p u, fderiv ℝ F p v] by
      funext i
      fin_cases i <;> rfl]
  rfl

theorem congr (J : E → E) (h : f =ᶠ[𝓝 p] g) (u v : E) :
    hessian J f u v p = hessian J g u v p := by
  have he (a : E) : dir a f =ᶠ[𝓝 p] dir a g := by
    filter_upwards [eventually_eventually_nhds.mpr h] with y hy
    exact congrArg (fun L : E →L[ℝ] ℝ => L a) (EventuallyEq.fderiv_eq hy)
  have hh (a b : E) : dir a (dir b f) p = dir a (dir b g) p :=
    congrArg (fun L : E →L[ℝ] ℝ => L a) (he b).fderiv_eq
  simp only [hessian, hh]

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
