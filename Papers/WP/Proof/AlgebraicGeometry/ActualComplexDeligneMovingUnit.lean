import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMovingFactor

/-! A simple zero is the only moving zero on the whole closed subdisk.
The residual factor is analytic and invertible near each point of the subdisk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × ℂ → ℂ} {x : E}

open Metric

theorem extend_factor {q : E → ℂ} {c : E × ℂ → ℂ} {R : ℝ}
    (hq : AnalyticAt ℂ q x) (hx : q x = 0) (hc : AnalyticAt ℂ c (x, 0))
    (hn : c (x, 0) ≠ 0)
    (he : ∀ᶠ w in 𝓝 (x, (0 : ℂ)), f w = (w.2 - q w.1) * c w ∧ c w ≠ 0)
    (hf : ∀ z ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ f (x, z))
    (hz : ∀ z ∈ closedBall (0 : ℂ) R, z ≠ 0 → f (x, z) ≠ 0) :
    ∃ u : E × ℂ → ℂ, ∀ z ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ u (x, z) ∧ u (x, z) ≠ 0 ∧
      ∀ᶠ w in 𝓝 (x, z), f w = (w.2 - q w.1) * u w := by
  let g (w : E × ℂ) := w.2 - q w.1
  let u (w : E × ℂ) := if g w = 0 then c w else f w / g w
  refine ⟨u, ?_⟩
  intro z h
  by_cases h₀ : z = 0
  · subst z
    have h' : c =ᶠ[𝓝 (x, (0 : ℂ))] u := by
      filter_upwards [he] with w hw
      change c w = if g w = 0 then c w else f w / g w
      rw [hw.1]
      change c w = if g w = 0 then c w else g w * c w / g w
      split
      · rfl
      next hm => exact (mul_div_cancel_left₀ _ hm).symm
    refine ⟨hc.congr h', h'.eq_of_nhds ▸ hn, ?_⟩
    filter_upwards [he, h'] with w hw h₁
    rw [← h₁, hw.1]
  have hg : AnalyticAt ℂ g (x, z) := analyticAt_snd.sub (hq.comp analyticAt_fst)
  have hm : g (x, z) ≠ 0 := by simpa [g, hx] using h₀
  have hh : (f / g) =ᶠ[𝓝 (x, z)] u := by
    filter_upwards [hg.continuousAt.eventually_ne hm] with w hw
    exact (ite_eq_right hw).symm
  refine ⟨((hf z h).div hg hm).congr hh, ?_, ?_⟩
  · rw [← hh.eq_of_nhds]
    exact div_ne_zero (hz z h h₀) hm
  filter_upwards [hh, hg.continuousAt.eventually_ne hm] with w hw hw'
  rw [← hw, Pi.div_apply]
  exact (mul_div_cancel₀ _ hw').symm

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division
