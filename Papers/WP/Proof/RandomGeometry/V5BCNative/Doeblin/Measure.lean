import Papers.WP.Proof.RandomGeometry.V5BCNative.Doeblin.Density

/-! Pointwise comparison lifted to the same literal restricted-Lebesgue
withDensity measures. This intermediate theorem contains no Markov-law field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.Doeblin
open Set MeasureTheory
open scoped ENNReal

theorem measure_minorization (F H : ℝ → ℝ) (L q c C D : ℝ)
    (hL : 0 < L) (hc : 0 < c) (hC : 0 < C) (hD : 0 < D)
    (hF : ContinuousOn F (Icc 0 L))
    (hlower : ∀ a ∈ Icc (0 : ℝ) L, c ≤ F a)
    (hH : ∀ θ ∈ Ico (0 : ℝ) L, 0 < H θ)
    (hupper : ∀ θ ∈ Ico (0 : ℝ) L, H θ ≤ C * (L - θ))
    (hderiv : ∀ b ∈ Ico (0 : ℝ) L, |deriv H (L - b)| ≤ D * (L - b)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ θ ∈ Ico (0 : ℝ) L,
      ENNReal.ofReal ε •
          (volume.restrict (Ico (0 : ℝ) L)).withDensity
            (fun b => ENNReal.ofReal (H b * deriv H (L - b) / q)) ≤
        (volume.restrict (Ico (0 : ℝ) L)).withDensity
          (fun b => ENNReal.ofReal
            (2 * H b / H θ * ∫ a in Icc (max 0 (θ - b)) (L - b), F a)) := by
  obtain ⟨ε, he, he1, hpoint⟩ :=
    pointwise_minorization F H L q c C D hL hc hC hD hF hlower hH hupper hderiv
  refine ⟨ε, he, he1, ?_⟩
  intro θ hθ
  rw [← withDensity_smul' (μ := volume.restrict (Ico (0 : ℝ) L))
    (ENNReal.ofReal ε) (fun b => ENNReal.ofReal (H b * deriv H (L - b) / q))
    ENNReal.ofReal_ne_top]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_Ico] with b hb
  change ENNReal.ofReal ε * ENNReal.ofReal (H b * deriv H (L - b) / q) ≤ _
  rw [← ENNReal.ofReal_mul he.le]
  exact ENNReal.ofReal_le_ofReal (hpoint θ hθ b hb)

end WP.V5.Brownian.Doeblin
