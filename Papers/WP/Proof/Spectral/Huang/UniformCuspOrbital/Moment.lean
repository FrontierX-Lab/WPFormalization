import Papers.WP.Proof.Spectral.Huang.PositiveDensityLimit.ApproximationLimit

noncomputable section
set_option autoImplicit false
open scoped Topology
universe u
namespace WP.V5.Spectral.CuspUniform
open MeasureTheory Filter

/-- Genuine eventual first absolute moment from probability L1 convergence. -/
theorem eventual_absolute_moment {X : ℕ → Type u} [∀ i, MeasurableSpace (X i)]
    (mu : ∀ i, Measure (X i)) (Z : ∀ i, X i → ℝ)
    (hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (mu i))
    (hInt : ∀ᶠ i in atTop, Integrable (Z i) (mu i)) (m : ℝ)
    (hL1 : Tendsto (fun i => ∫ x, |Z i x - m| ∂mu i) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, (∫ x, |Z i x| ∂mu i) ≤ C := by
  refine ⟨|m| + 1, by positivity, ?_⟩
  filter_upwards [hprob, hInt, (tendsto_order.mp hL1).2 1 zero_lt_one] with i hi hZi herror
  let : IsProbabilityMeasure (mu i) := hi
  have hdiff : Integrable (fun x => |Z i x - m|) (mu i) :=
    (hZi.sub (integrable_const m)).abs
  calc
    (∫ x, |Z i x| ∂mu i) ≤ ∫ x, |Z i x - m| + |m| ∂mu i := by
      apply integral_mono hZi.abs (hdiff.add (integrable_const |m|))
      intro x
      simpa only [Pi.add_apply, sub_zero] using abs_sub_le (Z i x) m 0
    _ = (∫ x, |Z i x - m| ∂mu i) + |m| := by
      rw [integral_add hdiff (integrable_const |m|)]
      simp only [integral_const, probReal_univ, one_smul]
    _ ≤ |m| + 1 := by linarith

/-- Changing g to n in an absolute first-moment bound needs only a positive
lower density bound; it does not assume uniformity in a varying density. -/
theorem rescale_absolute_moment {X : Type u} [MeasurableSpace X]
    (mu : Measure X) (Z : X → ℝ) (g n a C : ℝ)
    (hg : 0 < g) (hn : 0 < n) (ha : 0 < a)
    (hd : a * g ≤ n)
    (hC : (∫ x, |Z x / g| ∂mu) ≤ C) :
    (∫ x, |Z x / n| ∂mu) ≤ C / a := by
  have he : (fun x => |Z x / n|) = fun x => (g / n) * |Z x / g| := by
    funext x
    rw [abs_div, abs_div, abs_of_pos hg, abs_of_pos hn]
    field_simp
  have hratio : g / n ≤ 1 / a := by
    apply (div_le_div_iff₀ hn ha).mpr
    simpa only [one_mul, mul_one, mul_comm] using hd
  rw [he, integral_const_mul]
  calc
    g / n * (∫ x, |Z x / g| ∂mu) ≤ (1 / a) * (∫ x, |Z x / g| ∂mu) :=
      mul_le_mul_of_nonneg_right hratio (integral_nonneg (fun x => abs_nonneg _))
    _ ≤ (1 / a) * C := mul_le_mul_of_nonneg_left hC (by positivity)
    _ = C / a := by ring

end WP.V5.Spectral.CuspUniform
