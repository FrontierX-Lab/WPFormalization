import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartRaw.Raw
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A finite real initial random term needs NO moment assumption. The
literal bounded truncation tends to zero by genuine dominated convergence. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.BC.OriginalSourceFCLT

def truncatedInitialTerm {Ω : Type*} (X : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  min 1 (|X ω|/Real.sqrt ((n+1 : ℕ) : ℝ))

lemma truncatedInitialTerm_nonneg {Ω : Type*} (X : Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ truncatedInitialTerm X n ω :=
  le_min (by norm_num) (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

lemma measurable_truncatedInitialTerm {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (hX : Measurable X) (n : ℕ) : Measurable (truncatedInitialTerm X n) :=
  measurable_const.min (hX.abs.div_const _)

lemma truncatedInitialTerm_tendsto {Ω : Type*} (X : Ω → ℝ) (ω : Ω) :
    Tendsto (fun n => truncatedInitialTerm X n ω) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hs := Real.tendsto_sqrt_atTop.comp hN
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).min
    (hs.const_div_atTop |X ω|)
  change Tendsto (fun n : ℕ => min 1 (|X ω|/Real.sqrt ((n+1 : ℕ) : ℝ))) atTop (𝓝 0)
  simpa only [Function.comp_apply,min_eq_right zero_le_one] using h

lemma integrable_truncatedInitialTerm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X) (n : ℕ) :
    Integrable (truncatedInitialTerm X n) μ := by
  apply Integrable.of_bound (measurable_truncatedInitialTerm X hX n).aestronglyMeasurable 1
  exact ae_of_all _ (fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (truncatedInitialTerm_nonneg X n ω)]
    exact min_le_left _ _)

theorem truncatedInitialTerm_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X) :
    Tendsto (fun n => ∫ ω, truncatedInitialTerm X n ω ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (bound := fun _ => (1 : ℝ))
    (f := fun _ => (0 : ℝ))
    (fun n => (measurable_truncatedInitialTerm X hX n).aestronglyMeasurable) (integrable_const 1)
    (fun n => ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (truncatedInitialTerm_nonneg X n ω)]
      exact min_le_left _ _))
    (ae_of_all _ (truncatedInitialTerm_tendsto X))
  simpa only [integral_zero] using h

end WP.V5.Brownian.BC.OriginalSourceFCLT
