import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Count
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.RetainedWindowMean
import Papers.WP.Proof.Spectral.Huang.Mean.MultiplierWindow.Window

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.NormalSourceMean
open WP.External WP.V5.Local.WPSource CriticalCountProof CriticalMeanProof
  CriticalMeanSource DetectorProof Set MeasureTheory Real Filter Polynomial
open scoped _root_.Topology

/-- Remove retained weights using proved count bounds along the same
physical spectrum and WP probability. -/
theorem critical_mean_with_realization_weighted_from_sequence_count {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (V : ActualExceptionalRealization G H A b) (g n : ℕ → ℕ) (c : ℝ) (hg : Tendsto g atTop atTop) (hc0 : 0<c)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c))
    (hCount : ∀ ε : ℝ, 0<ε → ε<1/4 → SequenceWindowCountBound G S g n (1/4-ε))
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) :
    (∀ᶠ i : ℕ in atTop,Integrable (fun X=>exceptionalStatistic S b X (fun x=>x*ξ x))
      (wpProbability G (g i) (n i))) ∧
    Tendsto (fun i=>expectedExceptionalStatistic G S b (g i) (n i) (fun x=>x*ξ x)) atTop
      (𝓝 (c^2/2 * ∫ x : AboveOne,x.val*ξ x.val ∂V.eta)) := by
  obtain ⟨a⟩ := ActualMeanCorrection.actual_smooth_polynomial_approximation b (2*V.extension.exponent+2) ξ hξ
  obtain ⟨σ,hσ,his,hmean⟩ := critical_smooth_mean_with_approximation G H A B W D S R b d V
    g n c hg hc0 hc ξ hξ a
  let Q : ℕ → ℕ := fun i=>huangPowerDegree σ (g i)
  have hQgrows : Tendsto Q atTop atTop := (huangPowerDegree_tendsto σ hσ).comp hg
  have hQ1 := hQgrows.eventually (eventually_ge_atTop 1)
  obtain ⟨ε,F,hε,hεq,hF,hbound,hwindow⟩ := MultiplierWindow.multiplier_test_window_proved b ξ hξ
  have hw : ∀ ell : ℝ,0<ell → ell<1/4 → 1/4-ε<ell →
      exceptionalMultiplier b ell*ξ (exceptionalMultiplier b ell)=0 :=
    fun ell hpos hquarter=>(hwindow ell hpos hquarter).2
  have hn := sequence_cusps_positive g n c hc0 hc
  obtain ⟨Cc,_hCc,hcount⟩ := hCount ε hε hεq
  have hcountBound := hcount.mono (fun _ h => h.2)
  have hcount0 : ∀ᶠ i : ℕ in atTop,
      0≤huangExpectedPositiveCount G S (g i) (n i) (1/4-ε) :=
    Filter.Eventually.of_forall fun i=>integral_nonneg fun X=>Nat.cast_nonneg _
  have hα : 0<2*sqrt ε*d.length := by
    have hL : 0<d.length := by linarith [d.length_ge_one]
    positivity
  have hloss := (bounded_count_loss_tendsto (2*sqrt ε*d.length) Cc hα Q hQgrows
    (fun i=>huangExpectedPositiveCount G S (g i) (n i) (1/4-ε)) hcount0 hcountBound).const_mul F
  simp only [mul_zero] at hloss
  have hboth : ∀ᶠ i : ℕ in atTop,
      Integrable (fun X=>exceptionalStatistic S b X (fun x=>x*ξ x)) (wpProbability G (g i) (n i)) ∧
      |expectedExceptionalStatistic G S b (g i) (n i) (fun x=>x*ξ x)-
        expectedSmoothTrace A B W S R (g i) (n i) b d.length (Q i) (fun x=>x*ξ x)|≤
        F*(exp (-(2*sqrt ε*d.length)*(Q i:ℝ))*huangExpectedPositiveCount G S (g i) (n i) (1/4-ε)) := by
    filter_upwards [hg.eventually (eventually_ge_atTop 3),hn,hQ1,his,hcount]
      with i hgi hni hQi hsi hci
    have hs : WP.Stable (g i) (n i) := by unfold WP.Stable;omega
    have his' : Integrable (fun X=>smoothRemovedTrace A B W S R (g i) (n i) hs X b d.length (Q i)
        (fun x=>x*ξ x)) (wpProbability G (g i) (n i)) := by
      simpa only [totalSmoothTrace,dite_eq_left hs] using hsi
    have hb := expected_retained_trace_loss G H A B W S R b d ξ hξ ε F hε hεq hF hbound hw
      (g i) (n i) (Q i) hgi hni hQi hci.1 his'
    simpa only [expectedSmoothTrace,totalSmoothTrace,dite_eq_left hs,mul_assoc] using hb
  refine ⟨hboth.mono (fun _ h=>h.1),?_⟩
  have hdiff : Tendsto (fun i=>expectedExceptionalStatistic G S b (g i) (n i) (fun x=>x*ξ x)-
      expectedSmoothTrace A B W S R (g i) (n i) b d.length (Q i) (fun x=>x*ξ x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hloss
    filter_upwards [hboth] with i hi
    simpa only [Real.norm_eq_abs] using hi.2
  convert hdiff.add hmean using 1
  · funext i
    ring
  · simp only [zero_add]

/-- The uniform critical estimate gives the required sequence window bound
on the same normalized WP probability. -/
lemma sequence_window_count_of_critical_expected_count {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G} {S : SpectralGeometry H}
    (g n : ℕ → ℕ) (c : ℝ) (hg : Tendsto g atTop atTop) (hc0 : 0<c)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c)) (ε : ℝ)
    (hCount : CriticalExpectedCountBound G H S (c+1) ε) :
    SequenceWindowCountBound G S g n (1/4-ε) := by
  let M := c+1
  have hM : 0<M := by dsimp [M]; linarith
  have henv := sequence_cusp_envelope g n c M hg hc (by dsimp [M]; linarith)
  have hn := sequence_cusps_positive g n c hc0 hc
  obtain ⟨C,hC,hcount⟩ := hCount
  refine ⟨C*M^2,by positivity,?_⟩
  filter_upwards [hg.eventually hcount,hn,henv,hg.eventually (eventually_ge_atTop 1)] with i hi hni hei hgi
  obtain ⟨hI,hB⟩ := hi (n i) hni hei
  refine ⟨hI,hB.trans ?_⟩
  have h := envelope_square_ratio hM (by omega : 0<g i) hei
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h hC.le

/-- The critical spectral mean using a uniform positive count estimate. -/
theorem critical_mean_with_realization_weighted_from_count {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (V : ActualExceptionalRealization G H A b) (g n : ℕ → ℕ) (c : ℝ) (hg : Tendsto g atTop atTop) (hc0 : 0<c)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c))
    (hCount : ∀ ε : ℝ, 0<ε → ε<1/4 → CriticalExpectedCountBound G H S (c+1) ε)
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) :
    (∀ᶠ i : ℕ in atTop,Integrable (fun X=>exceptionalStatistic S b X (fun x=>x*ξ x))
      (wpProbability G (g i) (n i))) ∧
    Tendsto (fun i=>expectedExceptionalStatistic G S b (g i) (n i) (fun x=>x*ξ x)) atTop
      (𝓝 (c^2/2 * ∫ x : AboveOne,x.val*ξ x.val ∂V.eta)) :=
  critical_mean_with_realization_weighted_from_sequence_count G H A B W D S R b d V g n c hg hc0 hc
    (fun ε hε hεq => sequence_window_count_of_critical_expected_count g n c hg hc0 hc ε
      (hCount ε hε hεq)) ξ hξ

/- OWN removal of retained weights from the actual critical statistic.
Every count/rate hypothesis is produced by the true source chain above;
no limiting mean or expected-count field is assumed. Exactly approved
trace/detector scopes and the new normal source chain remain explicit. -/
theorem critical_mean_with_realization_weighted {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (V : ActualExceptionalRealization G H A b) (g n : ℕ → ℕ) (c : ℝ) (hg : Tendsto g atTop atTop) (hc0 : 0<c)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c))
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) :
    (∀ᶠ i : ℕ in atTop,Integrable (fun X=>exceptionalStatistic S b X (fun x=>x*ξ x))
      (wpProbability G (g i) (n i))) ∧
    Tendsto (fun i=>expectedExceptionalStatistic G S b (g i) (n i) (fun x=>x*ξ x)) atTop
      (𝓝 (c^2/2 * ∫ x : AboveOne,x.val*ξ x.val ∂V.eta)) :=
  critical_mean_with_realization_weighted_from_count G H A B W D S R b d V g n c hg hc0 hc
    (fun ε hε hεq => critical_actual_expected_count G H A B W D S R b d (c+1) ε
      (by linarith) hε hεq) ξ hξ

end WP.V5.Spectral.NormalSourceMean
