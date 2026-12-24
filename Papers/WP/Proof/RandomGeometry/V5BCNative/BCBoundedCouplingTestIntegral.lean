import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! A bounded test integral can be compared using one coupling and the
measure of its exceptional set. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory

namespace WP.V5.Brownian.BC

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- If two evaluations differ by at most `ε` on a measurable good set,
the comparison of their two marginal integrals costs at most twice the
test bound on the complementary mass. -/
theorem abs_integral_sub_le_of_coupling (μ : Measure (A × B)) [IsProbabilityMeasure μ]
    {f : A → ℝ} {g : B → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M ε : ℝ} (hε : 0 ≤ ε)
    (hfM : ∀ x, |f x| ≤ M) (hgM : ∀ y, |g y| ≤ M)
    {S : Set (A × B)} (hS : MeasurableSet S)
    (hGood : ∀ q ∉ S, |f q.1 - g q.2| ≤ ε) :
    |(∫ x, f x ∂μ.map Prod.fst) - (∫ y, g y ∂μ.map Prod.snd)| ≤
      ε + (2 * M) * μ.real S := by
  let F : A × B → ℝ := f ∘ Prod.fst
  let G : A × B → ℝ := g ∘ Prod.snd
  let e : A × B → ℝ := fun _ => ε
  let b : A × B → ℝ := S.indicator (fun _ => 2 * M)
  have hF : Integrable F μ :=
    Integrable.of_bound (hf.comp measurable_fst).aestronglyMeasurable M
      (ae_of_all _ fun q => by simpa [F, Real.norm_eq_abs] using hfM q.1)
  have hG : Integrable G μ :=
    Integrable.of_bound (hg.comp measurable_snd).aestronglyMeasurable M
      (ae_of_all _ fun q => by simpa [G, Real.norm_eq_abs] using hgM q.2)
  have he : Integrable e μ := integrable_const _
  have hb : Integrable b μ := (integrable_const _).indicator hS
  rw [integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
  change |(∫ q, F q ∂μ) - (∫ q, G q ∂μ)| ≤ _
  rw [← integral_sub hF hG]
  calc
    |∫ q, (F - G) q ∂μ| ≤ ∫ q, ‖(F - G) q‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (F - G)
    _ ≤ ∫ q, e q + b q ∂μ := by
      apply integral_mono_ae (hF.sub hG).norm (he.add hb)
      filter_upwards with q
      change ‖f q.1 - g q.2‖ ≤ ε + b q
      rw [Real.norm_eq_abs]
      by_cases hq : q ∈ S
      · rw [show b q = 2 * M from indicator_of_mem hq _]
        have hTriangle : |f q.1 - g q.2| ≤ |f q.1| + |g q.2| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f q.1) (-g q.2)
        linarith [hfM q.1, hgM q.2]
      · simpa only [b, indicator_of_notMem hq, add_zero] using hGood q hq
    _ = _ := by
      rw [integral_add he hb, show e = (fun _ => ε) from rfl,
        show b = S.indicator (fun _ => 2 * M) from rfl,
        integral_const, integral_indicator_const _ hS]
      simp [measureReal_def, mul_comm (μ S).toReal]

end WP.V5.Brownian.BC
