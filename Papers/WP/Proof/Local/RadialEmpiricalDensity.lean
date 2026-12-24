import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Finite lower density at a mass-typical point rules out singular volume. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal unitInterval

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

def meshWidth (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem meshWidth_pos (n : ℕ) : 0 < meshWidth n := by unfold meshWidth; positivity

theorem meshWidth_tendsto : Tendsto meshWidth atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall meshWidth_pos⟩

/-- Differentiate Lebesgue measure with respect to the sampled distribution itself. -/
theorem occupation_ac_of_lower_density {T : Type*} [MeasurableSpace T]
    (m : Measure T) [IsFiniteMeasure m] (f : T → ℝ) (hf : Measurable f)
    (h : ∀ᵐ t ∂m, liminf (fun n => (m.map f) (closedBall (f t) (meshWidth n)) /
      ENNReal.ofReal (2 * meshWidth n)) atTop < ∞) :
    m.map f ≪ (volume : Measure ℝ) := by
  let ν := m.map f
  have hdiff := Besicovitch.ae_tendsto_rnDeriv (volume : Measure ℝ) ν
  have hpos : ∀ᵐ x ∂ν, (volume : Measure ℝ).rnDeriv ν x ≠ 0 := by
    refine (ae_map_iff hf.aemeasurable
      (measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) measurable_const).compl).mpr ?_
    filter_upwards [h, ae_of_ae_map hf.aemeasurable hdiff] with t ht hd
    intro he
    have hlim := hd.comp meshWidth_tendsto
    rw [he] at hlim
    have hi := (show Continuous (fun x : ℝ≥0∞ => x⁻¹) by fun_prop).continuousAt.tendsto.comp hlim
    simp only [Function.comp_def, ENNReal.inv_zero, Real.volume_closedBall] at hi
    have hinv (n : ℕ) :
        (ENNReal.ofReal (2 * meshWidth n) / ν (closedBall (f t) (meshWidth n)))⁻¹ =
          ν (closedBall (f t) (meshWidth n)) / ENNReal.ofReal (2 * meshWidth n) :=
      ENNReal.inv_div (Or.inr ENNReal.ofReal_ne_top)
        (Or.inr (ENNReal.ofReal_pos.mpr (mul_pos zero_lt_two (meshWidth_pos n))).ne')
    simp_rw [hinv] at hi
    exact ht.ne hi.liminf_eq
  rw [← Measure.ae_le_iff_absolutelyContinuous]
  intro s hs
  exact hpos.mp (Measure.ae_rnDeriv_ne_zero_imp_of_ae ν hs)

theorem finite_liminf_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → Ω → ℝ≥0∞) (hF : ∀ n, Measurable (F n)) {K : ℝ≥0∞}
    (hK : K ≠ ∞) (h : ∀ n, (∫⁻ x, F n x ∂P) ≤ K) :
    ∀ᵐ x ∂P, liminf (fun n => F n x) atTop < ∞ := by
  refine ae_lt_top (Measurable.liminf hF) (ne_top_of_le_ne_top hK ?_)
  exact (lintegral_liminf_le hF).trans
    (liminf_le_of_frequently_le (Eventually.of_forall h).frequently)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
