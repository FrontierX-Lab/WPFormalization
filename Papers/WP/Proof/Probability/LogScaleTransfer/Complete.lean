import Papers.WP.Proof.Probability.LogScaleTransfer.WeakZero
import Papers.WP.Proof.Probability.LogScaleTransfer.Normalization
import Papers.WP.Proof.Probability.AlmostSureContinuousMapping
import Papers.WP.Proof.Probability.PointMeasureDilationSlutsky

/-! The original full logarithmic-volume transfer, retaining varying probability spaces. -/
noncomputable section
namespace WP.V5.Brownian
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

theorem volume_log_exponent_proved {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ωlimit : Type*} [MeasurableSpace Ωlimit]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Ωlimit) [IsProbabilityMeasure Q]
    (X : (n : ℕ) → Ω n → ℝ) (Z : Ωlimit → ℝ)
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z Q)
    (hXpos : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, 0 < X n ω) (hZpos : ∀ᵐ ω ∂Q, 0 < Z ω)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (v : ℝ) (hv : 0 < v)
    (hnormalized : WP.Probability.LawConverges P
      (fun n ω => X n ω / (v * scale n ^ 4)) Q Z) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω |
        ε ≤ |Real.log (X n ω) / Real.log (scale n) - 4|}) atTop (𝓝 0) := by
  let Y : (n : ℕ) → Ω n → ℝ := fun n ω => X n ω / (v * scale n ^ 4)
  have hY (n : ℕ) : AEMeasurable (Y n) (P n) := (hX n).div_const _
  have hL (n : ℕ) : AEMeasurable
      (fun ω => Real.log (Y n ω) + Real.log v) (P n) := by fun_prop
  have hLlim : AEMeasurable (fun ω => Real.log (Z ω) + Real.log v) Q := by fun_prop
  have hLogLaw : WP.Probability.LawConverges P
      (fun n ω => Real.log (Y n ω) + Real.log v)
      Q (fun ω => Real.log (Z ω) + Real.log v) := by
    apply WP.Probability.lawConverges_comp_of_ae_continuous P Y Q Z
      (fun y => Real.log y + Real.log v) hY hZ (by fun_prop) ?_ hnormalized
    filter_upwards [hZpos] with ω hω
    exact (Real.continuousAt_log hω.ne').add continuousAt_const
  have hinv : Tendsto (fun n => (Real.log (scale n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hscale)
  have hsmall : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => (P n).real {ω | δ ≤ dist ((Real.log (scale n))⁻¹) 0}) atTop (𝓝 0) := by
    intro δ hδ
    have hd : Tendsto (fun n => dist ((Real.log (scale n))⁻¹) 0) atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      simpa only [dist_self] using hinv.dist hc
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hd.eventually_lt_const hδ] with n hn
    have hempty : {ω : Ω n | δ ≤ dist ((Real.log (scale n))⁻¹) 0} = ∅ := by
      ext ω
      change (δ ≤ dist ((Real.log (scale n))⁻¹) 0) ↔ False
      exact iff_false_intro (not_le.mpr hn)
    simp only [hempty, measureReal_empty]
  have hPair := WP.Probability.lawConverges_prodMk_const P
    (fun n ω => Real.log (Y n ω) + Real.log v)
    (fun n (_ : Ω n) => (Real.log (scale n))⁻¹)
    Q (fun ω => Real.log (Z ω) + Real.log v) 0
    hL (fun _ => aemeasurable_const) hLlim hLogLaw hsmall
  have hZero : WP.Probability.LawConverges P
      (fun n ω => (Real.log (Y n ω) + Real.log v) * (Real.log (scale n))⁻¹)
      Q (fun _ => (0 : ℝ)) := by
    simpa only [mul_zero] using
      WP.Probability.lawConverges_continuous_comp P _ Q _
        (fun z : ℝ × ℝ => z.1 * z.2) (continuous_fst.mul continuous_snd) hPair
  have hTail := WP.Probability.LogScaleTransfer.tails_tendsto_zero_of_lawConverges_zero
    P Q _ (fun n => (hL n).mul_const _) hZero
  intro ε hε
  apply (hTail ε hε).congr'
  filter_upwards [hXpos, hscale.eventually_gt_atTop 1] with n hn hs
  apply measure_congr
  filter_upwards [hn] with ω hω
  rw [WP.Probability.LogScaleTransfer.quartic_log_normalization
    (X n ω) v (scale n) hω hv hs]

end WP.V5.Brownian
