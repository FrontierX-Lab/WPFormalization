import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMovingZero

/-! A simple relative zero factors by its moving linear equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × ℂ → ℂ} {x : E}

variable [CompleteSpace E]

theorem moving_factor (hf : AnalyticAt ℂ f (x, 0)) (h₀ : f (x, 0) = 0)
    (hd : deriv (fun z => f (x, z)) 0 ≠ 0) :
    ∃ (q : E → ℂ) (c : E × ℂ → ℂ), AnalyticAt ℂ q x ∧ q x = 0 ∧ AnalyticAt ℂ c (x, 0) ∧
      c (x, 0) ≠ 0 ∧ ∀ᶠ w in 𝓝 (x, (0 : ℂ)), f w = (w.2 - q w.1) * c w ∧ c w ≠ 0 := by
  obtain ⟨q, hq, hx, he⟩ := branch_zero hf h₀ hd
  let g (w : E × ℂ) := w.2 - q w.1
  have hg : AnalyticAt ℂ g (x, 0) := analyticAt_snd.sub (hq.comp analyticAt_fst)
  have h₁ : g (x, 0) = 0 := by simp [g, hx]
  have h₂ : deriv (fun z => g (x, z)) 0 ≠ 0 := by simp [g, hx]
  have h₃ : ∀ᶠ w in 𝓝 (x, (0 : ℂ)), g w = 0 → f w = 0 := by
    filter_upwards [(continuous_fst.tendsto (x, (0 : ℂ))).eventually he] with w hw
    intro hz
    exact (congrArg f (show w = (w.1, q w.1) from Prod.ext rfl (sub_eq_zero.mp hz))).trans hw
  obtain ⟨c, hc, hn, hv⟩ := unit hf hg h₁ (vertical_ne hg h₂) (vertical_ne hf hd) h₃
  exact ⟨q, c, hq, hx, hc, hn, hv.and (hc.continuousAt.eventually_ne hn)⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division
