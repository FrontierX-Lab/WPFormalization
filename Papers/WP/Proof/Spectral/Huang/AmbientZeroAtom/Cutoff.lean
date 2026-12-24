import Papers.WP.Proof.Spectral.Huang.LowEnergyLimit.Cutoff

noncomputable section
set_option autoImplicit false
universe u
namespace WP.V5.AmbientZeroAtom
open Set MeasureTheory Filter
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.PositiveDensityLimit
open scoped _root_.Topology CompactlySupported

/-- Pure cutoff transport on varying probability spaces. Finiteness is
derived a.e. from the genuine NN count integral, before using toReal. -/
theorem cutoff_integral_le_of_l1_count
    {X : ℕ → Type u} [∀ i, MeasurableSpace (X i)]
    (p : ∀ i, Measure (X i)) (mu : ∀ i, X i → Measure ActualOperator.LowEnergy)
    (scale : ℕ → ℝ) (hscale : ∀ᶠ i in atTop, 0 < scale i)
    (hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (p i))
    (nu : Measure ActualOperator.LowEnergy) (r C : ℝ)
    (F : C_c(ActualOperator.LowEnergy, ℝ)) (hF : ∀ e, F e ≤ 1)
    (hzero : ∀ e, r ≤ e.val → F e = 0)
    (hstat : ∀ᶠ i in atTop, Integrable (fun x => (∫ e, F e ∂mu i x) / scale i) (p i))
    (hL1 : Tendsto (fun i => ∫ x,
      |(∫ e, F e ∂mu i x) / scale i - (∫ e, F e ∂nu)| ∂p i) atTop (𝓝 0))
    (hcount : ∀ᶠ i in atTop,
      Measurable (fun x => mu i x {e | e.val ≤ r}) ∧
      Integrable (fun x => (mu i x {e | e.val ≤ r}).toReal) (p i) ∧
      (∫ x, (mu i x {e | e.val ≤ r}).toReal ∂p i) ≤ C * scale i * Real.sqrt r ∧
      (∫⁻ x, mu i x {e | e.val ≤ r} ∂p i) ≤ ENNReal.ofReal (C * scale i * Real.sqrt r)) :
    (∫ e, F e ∂nu) ≤ C * Real.sqrt r := by
  have hlim := expectation_tendsto_of_L1 p
    (fun i x => (∫ e, F e ∂mu i x) / scale i) hprob hstat (∫ e, F e ∂nu) hL1
  apply le_of_tendsto hlim
  filter_upwards [hscale, hstat, hcount] with i hsi hzi hci
  have hfinite : ∀ᵐ x ∂p i, mu i x {e | e.val ≤ r} < ⊤ :=
    ae_lt_top hci.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hci.2.2.2)
  calc
    _ ≤ ∫ x, (mu i x {e | e.val ≤ r}).toReal / scale i ∂p i := by
      apply integral_mono_ae hzi (hci.2.1.div_const _)
      filter_upwards [hfinite] with x hx
      apply div_le_div_of_nonneg_right _ hsi.le
      apply (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp
      apply integral_le_measure
      · intro e _; exact hF e
      · intro e he
        rw [hzero e (le_of_lt (lt_of_not_ge he))]
    _ = (∫ x, (mu i x {e | e.val ≤ r}).toReal ∂p i) / scale i := integral_div _ _
    _ ≤ C * Real.sqrt r := (div_le_iff₀ hsi).mpr (by nlinarith [hci.2.2.1])

end WP.V5.AmbientZeroAtom
