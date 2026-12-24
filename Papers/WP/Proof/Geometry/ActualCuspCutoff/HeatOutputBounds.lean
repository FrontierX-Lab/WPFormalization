import Papers.WP.Proof.Geometry.ActualCuspCutoff.SmoothingCutoff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The exact variance integration and displacement-to-plateau argument
used in Step 5 of Appendix N.3. The classical heat identities enter in
their displayed form on a single smooth heat output. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Spectral.PlanarCutoffs

private theorem variance_weight_integral (t : ℝ) :
    (∫ s in (0:ℝ)..t, Real.exp (-2*s)) = (1-Real.exp (-2*t))/2 := by
  let f (s : ℝ) := Real.exp (-2*s)/(-2)
  have hf (s : ℝ) : HasDerivAt f (Real.exp (-2*s)) s := by
    have h := (((hasDerivAt_id s).const_mul (-2)).exp).div_const (-2)
    convert h using 1 <;> simp [f,id_eq]
  have he := intervalIntegral.integral_deriv_eq_sub' (a:=0) (b:=t) f (funext fun s => (hf s).deriv)
    (fun s _ => (hf s).differentiableAt) (by fun_prop)
  rw [he]
  dsimp only [f]
  simp only [mul_zero,Real.exp_zero]
  ring

/-- The curvature (-1) gradient estimate and variance identity imply
the exact uniform gradient constant used in N.1. The hypothesis on the
second moment is the Markov bound for an input in ([0,1]). -/
theorem heat_gradient_bound_from_variance {t G m₁ m₂ : ℝ} (ht : 0 < t) (hm₂ : m₂ ≤ 1)
    (D : ℝ → ℝ) (hD : IntervalIntegrable D volume 0 t)
    (hV : m₂-m₁^2 = 2*∫ s in (0:ℝ)..t, D s)
    (hGradient : ∀ s ∈ Icc (0:ℝ) t, G ≤ Real.exp (2*s) * D s) :
    G ≤ (1-Real.exp (-2*t))⁻¹ := by
  have hExp : Continuous (fun s : ℝ => G*Real.exp (-2*s)) := by fun_prop
  have hBound : ∀ s ∈ Icc (0:ℝ) t, G*Real.exp (-2*s) ≤ D s := by
    intro s hs
    have he := mul_le_mul_of_nonneg_right (hGradient s hs) (Real.exp_pos (-2*s)).le
    have hprod : Real.exp (2*s)*D s * Real.exp (-2*s) = D s := by
      calc
        _ = (Real.exp (2*s)*Real.exp (-2*s))*D s := by ring
        _ = _ := by rw [←Real.exp_add,show (2*s)+(-2*s)=0 by ring,Real.exp_zero,one_mul]
    rw [hprod] at he
    exact he
  have hInt := intervalIntegral.integral_mono_on ht.le (hExp.intervalIntegrable 0 t) hD hBound
  rw [intervalIntegral.integral_const_mul,variance_weight_integral] at hInt
  have hDen : 0 < 1-Real.exp (-2*t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [←one_div]
  apply (le_div_iff₀ hDen).mpr
  nlinarith only [hInt,hV,hm₂,sq_nonneg m₁]

/-- If the original unit input equals one on the whole low-displacement
event, the genuine expectation is at least (1-alpha). This is the
plateau implication for each original heat transition measure. -/
theorem heat_plateau_of_displacement {Ω : Type*} [MeasurableSpace Ω] (transition : Measure Ω)
    [IsProbabilityMeasure transition] (ball : Set Ω) (hball : MeasurableSet ball)
    (α : ℝ) (hα : 0 ≤ α) (hTail : transition ballᶜ ≤ ENNReal.ofReal α)
    (f : Ω → ℝ) (hf : ∀ x ∈ ball, f x = 1) :
    ENNReal.ofReal (1-α) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂transition := by
  have hMass : transition ball + transition ballᶜ = 1 := by
    rw [measure_add_measure_compl hball,measure_univ]
  have hMassR : (transition ball).toReal+(transition ballᶜ).toReal=1 := by
    rw [←ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),hMass,ENNReal.toReal_one]
  have ht : (transition ballᶜ).toReal ≤ α :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hα).mp hTail
  have hl : 1-α ≤ (transition ball).toReal := by linarith
  calc
    _ ≤ transition ball := by
      simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal hl
    _ = ∫⁻ x, ball.indicator (fun _ => (1:ℝ≥0∞)) x ∂transition := by
      rw [lintegral_indicator hball,lintegral_const,one_mul,Measure.restrict_apply_univ]
    _ ≤ _ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ ball <;> simp [Set.indicator, hx, hf x]

end WP.V5.Spectral.PlanarCutoffs
