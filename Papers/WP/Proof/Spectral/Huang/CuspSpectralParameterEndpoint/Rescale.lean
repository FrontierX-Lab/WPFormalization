import Papers.WP.Proof.Spectral.Huang.PositiveDensityLimit.ApproximationLimit

/-! Changing a deterministic normalization on varying actual probability
spaces. This local lemma does not assume a spectral mean or limit family. -/
set_option autoImplicit false
noncomputable section
universe u
namespace WP.V5.Spectral.CuspEndpoint
open MeasureTheory Filter
open scoped Topology

lemma L1_mul_tendsto {X : ℕ → Type u} [∀ i, MeasurableSpace (X i)]
    (mu : ∀ i, Measure (X i)) (Z : ∀ i, X i → ℝ)
    (hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (mu i))
    (hZ : ∀ᶠ i in atTop, Integrable (Z i) (mu i))
    (m : ℝ) (hL : Tendsto (fun i => ∫ x, |Z i x - m| ∂mu i) atTop (𝓝 0))
    (a : ℕ → ℝ) (a0 : ℝ) (ha : Tendsto a atTop (𝓝 a0)) :
    (∀ᶠ i in atTop, Integrable (fun x => a i * Z i x) (mu i)) ∧
    Tendsto (fun i => ∫ x, |a i * Z i x - a0*m| ∂mu i) atTop (𝓝 0) := by
  have hbound : ∀ᶠ i in atTop,
      (∫ x, |a i * Z i x - a0*m| ∂mu i) ≤
        |a i| * (∫ x, |Z i x - m| ∂mu i) + |a i - a0| * |m| := by
    filter_upwards [hprob, hZ] with i hpi hi
    let : IsProbabilityMeasure (mu i) := hpi
    have hleft : Integrable (fun x => |a i * Z i x - a0*m|) (mu i) := by
      simpa only [Pi.sub_apply] using ((hi.const_mul (a i)).sub (integrable_const (a0*m))).abs
    have hright : Integrable (fun x => |a i| * |Z i x - m|) (mu i) := by
      simpa only [Pi.sub_apply] using (hi.sub (integrable_const m)).abs.const_mul |a i|
    calc
      _ ≤ ∫ x, |a i| * |Z i x - m| + |a i - a0| * |m| ∂mu i := by
        apply integral_mono hleft (hright.add (integrable_const _))
        intro x
        change |a i * Z i x - a0*m| ≤ |a i| * |Z i x - m| + |a i - a0| * |m|
        calc
          _ = |a i*(Z i x - m)+(a i - a0)*m| := by congr 1; ring
          _ ≤ |a i*(Z i x - m)| + |(a i - a0)*m| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul]
      _ = _ := by
        rw [integral_add hright (integrable_const _), integral_const_mul]
        simp only [integral_const, probReal_univ, one_smul]
  refine ⟨hZ.mono (fun i hi => hi.const_mul (a i)), ?_⟩
  apply squeeze_zero' (Eventually.of_forall (fun i => integral_nonneg (fun _ => abs_nonneg _)))
    hbound
  simpa only [mul_zero, sub_self, abs_zero, zero_mul, add_zero] using
    (ha.abs.mul hL).add ((ha.sub_const a0).abs.mul_const |m|)

end WP.V5.Spectral.CuspEndpoint
