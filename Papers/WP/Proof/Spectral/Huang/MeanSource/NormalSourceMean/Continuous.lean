import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Complete
import Papers.WP.Proof.Spectral.FixedEnergy.SublinearContinuousMean
import Papers.WP.Proof.Spectral.Huang.PhysicalEnergy.PhysicalMeasure

/-! The continuous compact physical tests in Proposition 15.3. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z

namespace WP.V5.Spectral.NormalSourceMean

open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving
open CriticalCountProof CriticalMeanProof CriticalMeanSource ActualTraceReview PhysicalEnergy
open Filter MeasureTheory
open scoped _root_.Topology CompactlySupported

private theorem critical_physical_compact_mean_of_smooth {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : HuangCarrierGeometry G H} (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (V : ActualExceptionalRealization G H A b) (g n : ℕ → ℕ) (c : ℝ)
    (hc : 0 < c) (hMean : RealizedMeanTarget G H A S b V g n c) (F : C_c(ActualOperator.LowEnergy,ℝ)) :
    (∀ᶠ i in atTop, Integrable (fun X => sourceEnergyStatistic S X F) (wpProbability G (g i) (n i))) ∧
    Tendsto (fun i => ∫ X, sourceEnergyStatistic S X F ∂wpProbability G (g i) (n i)) atTop
      (𝓝 (c^2/2 * ∫ E : ActualOperator.LowEnergy, F E ∂physicalMeasure b V.eta)) := by
  let k : ℝ := c^2/2
  have hk : 0 < k := by dsimp [k]; positivity
  let : IsLocallyFiniteMeasure V.eta := V.locallyFinite
  obtain ⟨f,hf⟩ := physical_continuous_test_extension b F
  have hSmooth (φ : SmoothRayTest) :
      (∀ᶠ i in atTop, Integrable (fun X => exceptionalStatistic S b X φ / k)
        (wpProbability G (g i) (n i))) ∧
      Tendsto (fun i => ∫ X, exceptionalStatistic S b X φ / k ∂wpProbability G (g i) (n i))
        atTop (𝓝 (∫ x : AboveOne, φ x ∂V.eta)) := by
    obtain ⟨_,hInt,hLim⟩ := hMean φ ⟨φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset⟩
    refine ⟨hInt.mono (fun _ hi => hi.div_const k),?_⟩
    rw [V.integral_measureOnReal φ φ.continuous] at hLim
    have h := hLim.div_const k
    change Tendsto _ atTop (𝓝 (k*(∫ x : AboveOne, φ x ∂V.eta)/k)) at h
    rw [mul_div_cancel_left₀ _ hk.ne'] at h
    simpa only [expectedExceptionalStatistic,integral_div] using h
  obtain ⟨hI,hLim⟩ := continuous_ray_mean_from_smooth S R b g n (fun _ => k)
    (Eventually.of_forall (fun _ => hk.le)) V.eta hSmooth f
  have hTerm {i : ℕ} (X : G.Moduli (g i) (n i) (fun _ => 0)) :
      k*(exceptionalStatistic S b X (rayZeroExtend f)/k)=sourceEnergyStatistic S X F := by
    rw [mul_div_cancel₀ _ hk.ne', sourceEnergyStatistic_extension S b X F f hf]
  refine ⟨?_,?_⟩
  · filter_upwards [hI] with i hi
    exact (hi.const_mul k).congr (Eventually.of_forall hTerm)
  · have h := hLim.const_mul k
    rw [← physicalMeasure_integral b V.eta V.supported f] at h
    simp_rw [hf] at h
    apply h.congr
    intro i
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hTerm)

/-- The smooth and continuous parts of Proposition 15.3 on one actual
spectral source and for the same canonical exceptional measure. The energy
test is defined on all of `[0, 1/4)` and may be nonzero at zero. -/
theorem exists_actual_source_critical_compact_mean_of_native_bruin {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (hNative : ∀ (ε : ℝ), 0 < ε → ε < 1/4 →
      NativeBruinDetectorSource.{u,v,w,z} A B W b d.length ε d.length_ge_one) :
    ∃ V : ActualExceptionalRealization G H A b,
      ∀ (g n : ℕ → ℕ) (c : ℝ), Tendsto g atTop atTop → 0 < c →
        Tendsto (fun i => (n i : ℝ)/Real.sqrt (g i : ℝ)) atTop (𝓝 c) →
        RealizedMeanTarget G H A S b V g n c ∧ ∀ F : C_c(ActualOperator.LowEnergy,ℝ),
          (∀ᶠ i in atTop, Integrable (fun X => sourceEnergyStatistic S X F) (wpProbability G (g i) (n i))) ∧
          Tendsto (fun i => ∫ X, sourceEnergyStatistic S X F ∂wpProbability G (g i) (n i)) atTop
            (𝓝 (c^2/2 * ∫ E : ActualOperator.LowEnergy, F E ∂physicalMeasure b V.eta)) := by
  obtain ⟨V,hV⟩ := exists_actual_source_critical_mean_of_native_bruin G H A B W D S R b d hNative
  refine ⟨V,?_⟩
  intro g n c hg hc hRatio
  let hMean := hV g n c hg hc hRatio
  exact ⟨hMean,critical_physical_compact_mean_of_smooth S R b V g n c hc hMean⟩

/-- Proposition 15.3 on the actual physical spectrum, with one canonical
measure for its smooth multiplier and continuous compact physical tests. -/
theorem exists_actual_source_critical_compact_mean_from_spectral_trace {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump) :
    ∃ V : ActualExceptionalRealization G H A b,
      ∀ (g n : ℕ → ℕ) (c : ℝ), Tendsto g atTop atTop → 0 < c →
        Tendsto (fun i => (n i : ℝ)/Real.sqrt (g i : ℝ)) atTop (𝓝 c) →
        RealizedMeanTarget G H A S b V g n c ∧ ∀ F : C_c(ActualOperator.LowEnergy,ℝ),
          (∀ᶠ i in atTop, Integrable (fun X => sourceEnergyStatistic S X F) (wpProbability G (g i) (n i))) ∧
          Tendsto (fun i => ∫ X, sourceEnergyStatistic S X F ∂wpProbability G (g i) (n i)) atTop
            (𝓝 (c^2/2 * ∫ E : ActualOperator.LowEnergy, F E ∂physicalMeasure b V.eta)) := by
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  obtain ⟨V⟩ := exists_actual_exceptional_realization_of_actual_spectrum G H A B W D S R b d
  refine ⟨V,?_⟩
  intro g n c hg hc hRatio
  have hMean : RealizedMeanTarget G H A S b V g n c := by
    apply actual_source_critical_mean_with_data_from_sequence_count G H A B W D S R b d V g n c hg hc hRatio
    intro ε hε hεq
    exact critical_sequence_compact_low_count_of_smooth_trace G H A B W D S R b d V
      g n c hg hc hRatio (1/4-ε) (by linarith) (by linarith)
  exact ⟨hMean,critical_physical_compact_mean_of_smooth S R b V g n c hc hMean⟩

end WP.V5.Spectral.NormalSourceMean
