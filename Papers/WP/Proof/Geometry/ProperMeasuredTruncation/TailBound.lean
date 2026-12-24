import Papers.WP.Proof.Geometry.ProperCostIntegrability
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The exact exponential tail bound for an actually zero initial segment. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal
namespace WP.V5.MeasuredGeometry.ProperTruncation

theorem capped_exp_tail_le (f : ℝ≥0 → ℝ) (hf : Measurable f)
    (hn : ∀ r, 0 ≤ f r) (R : ℝ≥0) (hz : ∀ r, r ≤ R → f r = 0) :
    (∫ r : ℝ in Ioi 0, Real.exp (-r) * min 1 (f r.toNNReal)) ≤
      Real.exp (-(R : ℝ)) := by
  let b : ℝ → ℝ := (Ioi (R : ℝ)).indicator (fun r => Real.exp (-r))
  have hb : Integrable b volume :=
    (integrableOn_exp_neg_Ioi (R : ℝ)).integrable_indicator measurableSet_Ioi
  have hp : ∀ r : ℝ, 0 ≤ b r := fun r =>
    indicator_nonneg (fun _ _ => (Real.exp_pos _).le) r
  have hbound : ∀ r : ℝ, Real.exp (-r) * min 1 (f r.toNNReal) ≤ b r := by
    intro r
    by_cases hr : (R : ℝ) < r
    · change Real.exp (-r) * min 1 (f r.toNNReal) ≤
        (Ioi (R : ℝ)).indicator (fun r => Real.exp (-r)) r
      rw [indicator_of_mem (show r ∈ Ioi (R : ℝ) from hr)]
      calc Real.exp (-r) * min 1 (f r.toNNReal) ≤ Real.exp (-r) * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le
        _ = Real.exp (-r) := mul_one _
    · have hle : r.toNNReal ≤ R := by
        exact Real.toNNReal_le_iff_le_coe.mpr (le_of_not_gt hr)
      rw [hz r.toNNReal hle, min_eq_right zero_le_one, mul_zero]
      exact hp r
  calc
    (∫ r : ℝ in Ioi 0, Real.exp (-r) * min 1 (f r.toNNReal)) ≤
        ∫ r : ℝ in Ioi 0, b r :=
      integral_mono (ProperCosts.capped_exp_integrable f hf hn) hb.integrableOn hbound
    _ ≤ ∫ r : ℝ, b r :=
      setIntegral_le_integral hb (Filter.Eventually.of_forall hp)
    _ = Real.exp (-(R : ℝ)) := by
      rw [show b = (Ioi (R : ℝ)).indicator (fun r => Real.exp (-r)) from rfl,
        integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi]

end WP.V5.MeasuredGeometry.ProperTruncation
