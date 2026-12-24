import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDivisionUnit

/-! The vertical derivative of an analytic family of local equations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × ℂ → ℂ} {x : E}

theorem vertical (hf : AnalyticAt ℂ f (x, 0)) :
    fderiv ℂ f (x, 0) (0, 1) = deriv (fun z => f (x, z)) 0 := by
  have h := (hasFDerivAt_const (𝕜 := ℂ) x (0 : ℂ)).prodMk
    (hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ))
  have h' := hf.differentiableAt.hasFDerivAt.comp (0 : ℂ) h
  change _ = deriv (f ∘ fun z => (x, z)) 0
  rw [← fderiv_apply_one_eq_deriv, h'.fderiv]
  rfl

theorem vertical_ne (hf : AnalyticAt ℂ f (x, 0))
    (hd : deriv (fun z => f (x, z)) 0 ≠ 0) : fderiv ℂ f (x, 0) ≠ 0 := by
  intro he
  rw [← vertical hf, he] at hd
  exact hd rfl

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division
