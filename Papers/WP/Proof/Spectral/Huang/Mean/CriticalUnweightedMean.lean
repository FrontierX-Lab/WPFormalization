import Papers.WP.Proof.Spectral.Huang.Classical.HuangWeightedExtensionClassical
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalExpectedCount
import Papers.WP.Proof.Spectral.Huang.Mean.CriticalSmoothMean
import Papers.WP.Proof.Spectral.Huang.Mean.CriticalMeanTargetObjects

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External WP.V5.Local.WPSource CriticalCountProof DetectorProof
open Set MeasureTheory Real Filter Polynomial
open scoped _root_.Topology

/-- Own removal of all retained-mass weights in the critical mean. The actual
count integrability/rate is the complete frozen expected-count theorem. No UI
of actual spectral counts, critical mean, or Poisson law is a premise. -/
theorem critical_mean_weighted_test {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (g n : ℕ → ℕ) (c : ℝ) (hg : Tendsto g atTop atTop) (hc0 : 0<c)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c))
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) :
    (∀ᶠ i : ℕ in atTop,Integrable (fun X=>exceptionalStatistic S b X (fun x=>x*ξ x))
      (wpProbability G (g i) (n i))) ∧
    Tendsto (fun i=>expectedExceptionalStatistic G S b (g i) (n i) (fun x=>x*ξ x)) atTop
      (𝓝 (c^2/2 * ∫ x : AboveOne,x.val*ξ x.val ∂eta2 G H A b)) := by
  let d := huangClassicalPolynomialData G H A b
  let dW := sourceWeightedExtension G H A b
  let η := sourceExceptionalMeasure G H A b
  obtain ⟨a⟩ := smooth_polynomial_approximation b dW.order d.multiplier_gt_one ξ hξ
  obtain ⟨σ,hσ,his,hmean⟩ := critical_smooth_mean_with_approximation G H A B W S R b d dW η
    g n c hg hc0 hc ξ hξ a
  let Q : ℕ → ℕ := fun i=>huangPowerDegree σ (g i)
  have hQgrows : Tendsto Q atTop atTop := (huangPowerDegree_tendsto σ hσ).comp hg
  have hQ1 := hQgrows.eventually (eventually_ge_atTop 1)
  obtain ⟨ε,F,hε,hεq,hF,hbound,hwindow⟩ := multiplier_test_window b ξ hξ
  have hw : ∀ ell : ℝ,0<ell → ell<1/4 → 1/4-ε<ell →
      exceptionalMultiplier b ell*ξ (exceptionalMultiplier b ell)=0 :=
    fun ell hpos hquarter=>(hwindow ell hpos hquarter).2
  let M := c+1
  have hM : 0<M := by dsimp [M];linarith
  have henv := sequence_cusp_envelope g n c M hg hc (by dsimp [M];linarith)
  have hn := sequence_cusps_positive g n c hc0 hc
  obtain ⟨Cc,hCc,hcount⟩ := critical_actual_expected_count G H A B W S R b M ε hM hε hεq
  have hcountSeq := hg.eventually hcount
  have hcountBound : ∀ᶠ i : ℕ in atTop,
      huangExpectedPositiveCount G S (g i) (n i) (1/4-ε)≤Cc*M^2 := by
    filter_upwards [hcountSeq,hn,henv,hg.eventually (eventually_ge_atTop 1)] with i hci hni hei hgi
    have hb := (hci (n i) hni hei).2
    have hr := envelope_square_ratio hM (by omega : 0<g i) hei
    calc
      _ ≤ _ := hb
      _ = Cc*((n i+1:ℝ)^2/(g i:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr hCc.le
  have hcount0 : ∀ᶠ i : ℕ in atTop,
      0≤huangExpectedPositiveCount G S (g i) (n i) (1/4-ε) :=
    Filter.Eventually.of_forall fun i=>integral_nonneg fun X=>Nat.cast_nonneg _
  have hα : 0<2*sqrt ε*d.length := by
    have hL : 0<d.length := by linarith [d.length_ge_one]
    positivity
  have hloss := (bounded_count_loss_tendsto (2*sqrt ε*d.length) (Cc*M^2) hα Q hQgrows
    (fun i=>huangExpectedPositiveCount G S (g i) (n i) (1/4-ε)) hcount0 hcountBound).const_mul F
  simp only [mul_zero] at hloss
  have hboth : ∀ᶠ i : ℕ in atTop,
      Integrable (fun X=>exceptionalStatistic S b X (fun x=>x*ξ x)) (wpProbability G (g i) (n i)) ∧
      |expectedExceptionalStatistic G S b (g i) (n i) (fun x=>x*ξ x)-
        expectedSmoothTrace A B W S R (g i) (n i) b d.length (Q i) (fun x=>x*ξ x)|≤
        F*(exp (-(2*sqrt ε*d.length)*(Q i:ℝ))*huangExpectedPositiveCount G S (g i) (n i) (1/4-ε)) := by
    filter_upwards [hg.eventually (eventually_ge_atTop 3),hn,hQ1,his,hcountSeq,henv]
      with i hgi hni hQi hsi hci hei
    have hs : WP.Stable (g i) (n i) := by unfold WP.Stable;omega
    have his' : Integrable (fun X=>smoothRemovedTrace A B W S R (g i) (n i) hs X b d.length (Q i)
        (fun x=>x*ξ x)) (wpProbability G (g i) (n i)) := by
      simpa only [totalSmoothTrace,dite_eq_left hs] using hsi
    have hb := expected_retained_trace_loss G H A B W S R b d ξ hξ ε F hε hεq hF hbound hw
      (g i) (n i) (Q i) hgi hni hQi (hci (n i) hni hei).1 his'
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
  · simp only [zero_add,eta2,η]

end WP.V5.Spectral.CriticalMeanProof
