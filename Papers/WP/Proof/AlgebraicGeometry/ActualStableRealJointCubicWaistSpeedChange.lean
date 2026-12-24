import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinVertical

/-! Quadratic correction when rotation is measured in a second local parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {r b u : E → ℂ} {Y : E → E}

theorem spin_rate_change (hr : AnalyticAt ℂ r x) (hu : AnalyticAt ℂ u x)
    (hu₀ : u x ≠ 0) (he : ∀ᶠ y in 𝓝 x, b y = r y * u y)
    (hY : AnalyticAt ℂ Y x) (hd : ∀ᶠ y in 𝓝 x, fderiv ℂ r y (Y y) = 1) :
    ∃ L : E → ℂ, AnalyticAt ℂ L x ∧ ∀ᶠ y in 𝓝 x,
      fderiv ℂ b y (spinRate (r y) • Y y) = spinRate (b y) + b y ^ 2 * L y := by
  let d := fun y => fderiv ℂ u y (Y y)
  let a := 2 * (Real.pi : ℂ) * Complex.I
  have ha : AnalyticAt ℂ d x :=
    ((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear _).comp (hu.fderiv.prod hY)
  refine ⟨fun y => a * d y / u y ^ 2,
    (analyticAt_const.mul ha).div (hu.pow _) (pow_ne_zero _ hu₀),?_⟩
  have h : b =ᶠ[𝓝 x] r * u := he
  filter_upwards [hr.eventually_analyticAt,hu.eventually_analyticAt,h.eventuallyEq_nhds,
    hu.continuousAt.eventually_ne hu₀,hd] with y h₁ h₂ h₃ h₄ h₅
  rw [h₃.fderiv_eq,fderiv_mul h₁.differentiableAt h₂.differentiableAt,map_smul,
    add_apply,smul_apply,
    smul_apply,h₅,h₃.eq_of_nhds]
  simp only [smul_eq_mul,Pi.mul_apply,spinRate,d,a]
  field_simp
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
