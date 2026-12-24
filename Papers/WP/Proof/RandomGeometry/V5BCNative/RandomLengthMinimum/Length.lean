import Papers.WP.Proof.RandomGeometry.V5BCNative.PathMinimum.SourceLaw

/-! Finite decoration lengths need no moment assumption. These are genuine
bounded-truncation estimates on their given joint probability space. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.BC.RandomLengthMinimum
open WP.Probability Common OriginalSourceFCLT

def lengthError {Ω : Type*} (D : Ω → ℝ) (h : ℕ) (ω : Ω) : ℝ :=
  min 1 (|2*D ω|/Real.sqrt (h : ℝ))

lemma lengthError_nonneg {Ω : Type*} (D : Ω → ℝ) (h : ℕ) (ω : Ω) :
    0≤lengthError D h ω := le_min zero_le_one (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

lemma measurable_lengthError {Ω : Type*} [MeasurableSpace Ω] (D : Ω → ℝ)
    (hD : Measurable D) (h : ℕ) : Measurable (lengthError D h) :=
  measurable_const.min ((measurable_const.mul hD).abs.div_const _)

lemma integrable_lengthError {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Ω → ℝ) (hD : Measurable D) (h : ℕ) :
    Integrable (lengthError D h) μ := by
  apply Integrable.of_bound (measurable_lengthError D hD h).aestronglyMeasurable 1
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (lengthError_nonneg D h ω)]
    exact min_le_left _ _

theorem lengthError_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Ω → ℝ) (hD : Measurable D) :
    Tendsto (fun h : ℕ => ∫ ω, lengthError D h ω ∂μ) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact truncatedInitialTerm_mean_zero μ (fun ω => 2*D ω) (measurable_const.mul hD)

lemma min_one_distance_bound (x d a b : ℝ) (s : ℝ) (hs : 0 ≤ s) :
    min 1 (dist (x+b) (x+2*d/s+a)) ≤ min 1 (|2*d|/s)+|a-b| := by
  have hd : dist (x+b) (x+2*d/s+a) ≤ |2*d|/s+|a-b| := by
    rw [Real.dist_eq]
    calc
      |x+b-(x+2*d/s+a)| = |2*d/s+(a-b)| := by
        rw [show x+b-(x+2*d/s+a)= -(2*d/s+(a-b)) by ring,abs_neg]
      _ ≤ |2*d/s|+|a-b| := abs_add_le _ _
      _ = |2*d|/s+|a-b| := by rw [abs_div,abs_of_nonneg hs]
  exact (min_le_min_left _ hd).trans (min_one_add_bound _ _ (abs_nonneg _))

end WP.V5.Brownian.BC.RandomLengthMinimum
