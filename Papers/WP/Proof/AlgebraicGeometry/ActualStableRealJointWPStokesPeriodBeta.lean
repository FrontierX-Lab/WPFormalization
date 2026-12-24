import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesPeriod

/-! Detect an angular pole directly from the original smooth form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral Plane
open Physical.Liouville.Puncture

local notation "Ω" => ℂ → ℂ →L[ℝ] ℝ

local notation "P₀" => Physical.Liouville.Puncture.profile

variable {β e : Ω} {c : ℝ} {f : ℂ → ℝ}

theorem angular_cont {z : ℂ} (hz : z ≠ 0) : ContinuousAt angular z := by
  have h : ContinuousAt (fun w : ℂ => w⁻¹ • (ContinuousLinearMap.id ℝ ℂ)) z :=
    (continuousAt_id.inv₀ hz).smul continuousAt_const
  exact continuousAt_const.clm_comp h

theorem error_cont {z : ℂ} (hn : z ≠ 0) (hβ : ContinuousAt β z)
    (hf : ContDiffAt ℝ ∞ f z)
    (h : ∀ᶠ w in 𝓝 z, β w = (c / (2 * π)) • angular w + fderiv ℝ f w + e w) :
    ContinuousAt e z := by
  let q := fun w => (c / (2 * π)) • angular w + fderiv ℝ f w
  have h₁ := (continuousAt_const (y := c / (2 * π))).smul (angular_cont hn)
  have h₂ := (hf.fderiv_right (m := ∞) (by simp)).continuousAt
  have h₃ : ContinuousAt q z := h₁.add h₂
  have he : (fun w => β w - q w) =ᶠ[𝓝 z] e := by
    filter_upwards [h] with w hw
    exact (congrArg (fun a => a - q w) hw).trans (add_sub_cancel_left _ _)
  exact (hβ.sub h₃).congr he

theorem period_beta
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt β z ∧ ContDiffAt ℝ ∞ f z ∧
      β z = (c / (2 * π)) • angular z + fderiv ℝ f z + e z)
    (he : Tendsto (fun z => e z (Complex.I * z)) (𝓝[≠] (0 : ℂ)) (𝓝 0)) :
    ∃ ε > 0, Tendsto (fun m : ℕ => ∫ z in ball (0 : ℂ) ε,
      exterior (annulus (m + 1)) β z) atTop (𝓝 c) := by
  refine period (β := β) (e := e) (f := f) (c := c) ?_ he
  obtain ⟨r, hr, hm⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, ?_⟩
  intro z hmem
  have hr' : z ∈ ball (0 : ℂ) r := hmem.1
  have hn : z ≠ 0 := hmem.2
  have hz := hm hmem
  refine ⟨?_, hz.2⟩
  refine error_cont (c := c) hn hz.1 hz.2.1 ?_
  filter_upwards [isOpen_ball.mem_nhds hr', eventually_ne_nhds hn] with w hw hn'
  exact (hm ⟨hw, hn'⟩).2.2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
