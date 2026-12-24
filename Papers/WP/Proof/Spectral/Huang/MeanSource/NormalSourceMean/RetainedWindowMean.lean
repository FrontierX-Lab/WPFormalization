import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Smooth
import Papers.WP.Proof.Spectral.Huang.PositiveDensityTrace.RetainedPrefix

/-! Fixed spectral windows are bounded by their actual retained smooth means. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Spectral.NormalSourceMean

open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof
open Filter MeasureTheory Real
open scoped _root_.Topology

abbrev SequenceWindowCountBound {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {H : HyperbolicCurveGeometry.{u,v,w} G}
    (S : SpectralGeometry H) (g n : ℕ → ℕ) (t : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
    Integrable (fun X => (huangPositiveCount S X t:ℝ)) (wpProbability G (g i) (n i)) ∧
    huangExpectedPositiveCount G S (g i) (n i) t ≤ C

/-- A nonnegative retained test equal to one on the window controls its
actual positive count for every eventually growing cutoff sequence. -/
theorem sequence_count_le_retained_test_mean {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (L t u : ℝ) (hL : 1 ≤ L) (ht : 0 < t) (htu : t < u) (hu : u < 1/4)
    (ψ : ℝ → ℝ) (hpos : ∀ x, 0 ≤ ψ x)
    (hone : ∀ ell, 0 ≤ ell → ell ≤ t → ψ (exceptionalMultiplier b ell)=1)
    (hzero : ∀ ell, u < ell → ell < 1/4 → ψ (exceptionalMultiplier b ell)=0)
    (g n Q : ℕ → ℕ) (hg : ∀ᶠ i in atTop, 3 ≤ g i) (hn : ∀ᶠ i in atTop, 1 ≤ n i)
    (hQ : Tendsto Q atTop atTop)
    (hI : ∀ᶠ i in atTop, Integrable (fun X => totalSmoothTrace A B W S R (g i) (n i) X b L (Q i) ψ)
      (wpProbability G (g i) (n i))) :
    ∀ᶠ i in atTop, Integrable (fun X => (huangPositiveCount S X t:ℝ)) (wpProbability G (g i) (n i)) ∧
      huangExpectedPositiveCount G S (g i) (n i) t ≤
        2*expectedSmoothTrace A B W S R (g i) (n i) b L (Q i) ψ := by
  obtain ⟨Q₀,hQ₀,hDecay⟩ := PositiveDensityTrace.exists_retained_prefix_degree L t hL ht (htu.trans hu)
  filter_upwards [hg,hn,hQ.eventually (eventually_ge_atTop Q₀),hI] with i hg₀ hn₀ hQi hi
  have hs : WP.Stable (g i) (n i) := by unfold WP.Stable; omega
  have hpoint (X : G.Moduli (g i) (n i) (fun _ => 0)) : (huangPositiveCount S X t:ℝ) ≤
      2*totalSmoothTrace A B W S R (g i) (n i) X b L (Q i) ψ := by
    rw [totalSmoothTrace_of_stable A B W S R (g i) (n i) hs]
    exact PositiveDensityTrace.count_le_twice_retained_trace G H A B W S R b L t u
      hL ht htu hu ψ hpos (fun ell h₀ h₁ => hone ell h₀.le h₁)
      hzero (g i) (n i) (Q i) hg₀ hn₀ (hQ₀.trans hQi) (hDecay _ hQi) X
  have hMeas : AEStronglyMeasurable (fun X => (huangPositiveCount S X t:ℝ)) (wpProbability G (g i) (n i)) :=
    ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
      (measurable_positiveCount S (g i) (n i) t)).aestronglyMeasurable
  have hiCount : Integrable (fun X => (huangPositiveCount S X t:ℝ)) (wpProbability G (g i) (n i)) :=
    (hi.const_mul 2).mono' hMeas <| ae_of_all _ fun X => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact hpoint X
  refine ⟨hiCount,?_⟩
  simpa only [huangExpectedPositiveCount,expectedSmoothTrace,integral_const_mul] using
    integral_mono hiCount (hi.const_mul 2) hpoint

/-- The critical compressed smooth mean controls the count on each fixed
physical window along the same sequence. -/
theorem critical_sequence_compact_low_count_of_smooth_trace {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b) (V : ActualExceptionalRealization G H A b)
    (g n : ℕ → ℕ) (c : ℝ) (hg : Tendsto g atTop atTop) (hc : 0 < c)
    (hRatio : Tendsto (fun i => (n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c))
    (t : ℝ) (ht : 0 < t) (ht4 : t < 1/4) : SequenceWindowCountBound G S g n t := by
  obtain ⟨ψ,u,htu,hu,hψ,hpos,hone,hzero⟩ := ActualPrefix.exists_prefix_smooth_test b t ht ht4
  let ξ := testQuotient ψ
  have hξ := testQuotient_exceptional ψ hψ
  obtain ⟨a⟩ := ActualMeanCorrection.actual_smooth_polynomial_approximation b (2*V.extension.exponent+2) ξ hξ
  obtain ⟨σ,hσ,hI,hMean⟩ := critical_smooth_mean_with_approximation G H A B W D S R b d V
    g n c hg hc hRatio ξ hξ a
  simp only [ξ,testQuotient_cancel ψ hψ] at hI hMean
  let Q (i : ℕ) := huangPowerDegree σ (g i)
  have hCount := sequence_count_le_retained_test_mean A B W S R b d.length t u
    d.length_ge_one ht htu hu ψ (fun x => (hpos x).1) hone hzero g n Q
    (hg.eventually (eventually_ge_atTop 3)) (sequence_cusps_positive g n c hc hRatio)
    ((huangPowerDegree_tendsto σ hσ).comp hg) hI
  let m := c^2/2 * ∫ x : AboveOne, x.val * ξ x.val ∂V.eta
  have hb : ∀ᶠ i in atTop, expectedSmoothTrace A B W S R (g i) (n i) b d.length (Q i) ψ < |m|+1 :=
    hMean.eventually_lt_const (by linarith [le_abs_self m] : m < |m|+1)
  refine ⟨2*(|m|+1),by positivity,?_⟩
  filter_upwards [hCount,hb] with i hi hbi
  exact ⟨hi.1,hi.2.trans (mul_le_mul_of_nonneg_left hbi.le (by norm_num))⟩

end WP.V5.Spectral.NormalSourceMean
