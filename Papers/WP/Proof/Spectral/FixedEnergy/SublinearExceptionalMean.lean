import Papers.WP.Proof.Spectral.FixedEnergy.SublinearSmoothMean
import Papers.WP.Proof.Spectral.FixedEnergy.CompactLowCount
import Papers.WP.Proof.Spectral.Huang.Mean.MultiplierWindow.Window
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.RetainedWindowMean

/-! The unweighted exceptional spectrum on the sublinear scale. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false

universe u v w
namespace WP.V5.Spectral.NormalSourceMean
open WP.External WP.V5.Local.WPSource CriticalCountProof CriticalMeanProof
  CriticalMeanSource DetectorProof Set MeasureTheory Real Filter
open scoped _root_.Topology ENNReal

/-- A fixed-window expected count estimate on the same source as the
sublinear smooth trace. A nonnegative smooth window majorant retains at
least half of every counted eigenspace once the common cutoff grows. -/
theorem sublinear_sequence_compact_low_count_of_smooth_trace {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b) (V : ActualExceptionalRealization G H A b)
    (g n : ℕ → ℕ) (hg : Tendsto g atTop atTop) (hn : Tendsto n atTop atTop)
    (hτ : Tendsto (fun i => (g i : ℝ) / (n i + 1 : ℝ)) atTop atTop)
    (t : ℝ) (ht : 0 < t) (ht4 : t < 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      Integrable (fun X => (huangPositiveCount S X t : ℝ)) (wpProbability G (g i) (n i)) ∧
      huangExpectedPositiveCount G S (g i) (n i) t ≤ C * ((n i+1:ℝ)^2/(g i:ℝ)) := by
  obtain ⟨ψ,u,htu,hu,hψ,hpos,hone,hzero⟩ := ActualPrefix.exists_prefix_smooth_test b t ht ht4
  let ξ := testQuotient ψ
  have hξ := testQuotient_exceptional ψ hψ
  obtain ⟨a⟩ := ActualMeanCorrection.actual_smooth_polynomial_approximation b (2*V.extension.exponent+2) ξ hξ
  obtain ⟨σ,hσ,hI,hMean⟩ :=
    sublinear_smooth_mean_with_approximation G H A B W D S R b d V g n hg hn hτ ξ hξ a
  simp only [ξ,testQuotient_cancel ψ hψ] at hI hMean
  have hCancel (x : AboveOne) : x.val * testQuotient ψ x.val = ψ x.val :=
    congrFun (testQuotient_cancel ψ hψ) x.val
  simp only [hCancel] at hMean
  let Q (i : ℕ) := ⌊((g i:ℝ)/(n i+1:ℝ))^σ⌋₊
  have hQ : Tendsto Q atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [((tendsto_rpow_atTop hσ).comp hτ).eventually
      (eventually_ge_atTop (N:ℝ))] with i hi
    exact Nat.le_floor hi
  have hCount := sequence_count_le_retained_test_mean A B W S R b d.length t u
    d.length_ge_one ht htu hu ψ (fun x => (hpos x).1) hone hzero g n Q
    (hg.eventually (eventually_ge_atTop 3)) (hn.eventually (eventually_ge_atTop 1)) hQ hI
  let m := 1/2 * ∫ x : AboveOne, ψ x.val ∂V.eta
  have hb : ∀ᶠ i in atTop, expectedSmoothTrace A B W S R (g i) (n i) b d.length (Q i) ψ /
      ((n i+1:ℝ)^2/(g i:ℝ)) < |m|+1 :=
    hMean.eventually_lt_const (by linarith [le_abs_self m] : m < |m|+1)
  refine ⟨2*(|m|+1),by positivity,?_⟩
  filter_upwards [hg.eventually (eventually_ge_atTop 3),hCount,hb] with i hg₀ hi hbi
  have hScale : 0 < (n i+1:ℝ)^2/(g i:ℝ) := by
    have : 0 < (g i:ℝ) := by exact_mod_cast (show 0 < g i by omega)
    positivity
  refine ⟨hi.1,hi.2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hScale).mp hbi.le)
    (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

/-- The same physical eigenvalues with retained-mass weights removed using
the smooth window bound. The limit is the genuine canonical coefficient measure. -/
theorem sublinear_exceptional_weighted_test_mean {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b) (V : ActualExceptionalRealization G H A b)
    (g n : ℕ → ℕ) (hg : Tendsto g atTop atTop) (hn : Tendsto n atTop atTop)
    (hτ : Tendsto (fun i => (g i : ℝ) / (n i + 1 : ℝ)) atTop atTop)
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) :
    (∀ᶠ i : ℕ in atTop, Integrable (fun X => exceptionalStatistic S b X (fun x => x * ξ x))
      (wpProbability G (g i) (n i))) ∧
    Tendsto (fun i => expectedExceptionalStatistic G S b (g i) (n i) (fun x => x * ξ x) /
      ((n i + 1 : ℝ)^2 / (g i : ℝ))) atTop
        (𝓝 (1 / 2 * ∫ x : AboveOne, x.val * ξ x.val ∂V.eta)) := by
  obtain ⟨a⟩ := ActualMeanCorrection.actual_smooth_polynomial_approximation b (2 * V.extension.exponent + 2) ξ hξ
  obtain ⟨σ,hσ,his,hmean⟩ :=
    sublinear_smooth_mean_with_approximation G H A B W D S R b d V g n hg hn hτ ξ hξ a
  let Q : ℕ → ℕ := fun i => ⌊((g i : ℝ) / (n i + 1 : ℝ)) ^ σ⌋₊
  let scale : ℕ → ℝ := fun i => (n i + 1 : ℝ)^2 / (g i : ℝ)
  have hQgrows : Tendsto Q atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [((tendsto_rpow_atTop hσ).comp hτ).eventually
      (eventually_ge_atTop (N : ℝ))] with i hi
    exact Nat.le_floor hi
  obtain ⟨ε,F,hε,hεq,hF,hbound,hwindow⟩ := MultiplierWindow.multiplier_test_window_proved b ξ hξ
  have hw : ∀ ell : ℝ, 0 < ell → ell < 1/4 → 1/4-ε < ell →
      exceptionalMultiplier b ell * ξ (exceptionalMultiplier b ell) = 0 :=
    fun ell hpos hquarter => (hwindow ell hpos hquarter).2
  obtain ⟨C,_hC,hCount⟩ := sublinear_sequence_compact_low_count_of_smooth_trace G H A B W D S R b d V
    g n hg hn hτ (1/4-ε) (by linarith) (by linarith)
  have hgen : ∀ᶠ i in atTop, 3 ≤ g i := hg.eventually (eventually_ge_atTop 3)
  have hpos : ∀ᶠ i in atTop, 0 < scale i := hgen.mono fun i hi => by
    have : 0 < (g i : ℝ) := by exact_mod_cast (show 0 < g i by omega)
    dsimp [scale]
    positivity
  have hN0 : ∀ᶠ i in atTop, 0 ≤ huangExpectedPositiveCount G S (g i) (n i) (1/4-ε) / scale i :=
    hpos.mono fun _ hi => div_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) hi.le
  have hNbound : ∀ᶠ i in atTop, huangExpectedPositiveCount G S (g i) (n i) (1/4-ε) / scale i ≤ C := by
    filter_upwards [hCount,hpos] with i hi hs
    exact (div_le_iff₀ hs).mpr hi.2
  have hα : 0 < 2 * sqrt ε * d.length := by
    have hL : 0 < d.length := by linarith [d.length_ge_one]
    positivity
  have hloss := (bounded_count_loss_tendsto (2 * sqrt ε * d.length) C hα Q hQgrows
    (fun i => huangExpectedPositiveCount G S (g i) (n i) (1/4-ε) / scale i) hN0 hNbound).const_mul F
  simp only [mul_zero] at hloss
  have hboth : ∀ᶠ i : ℕ in atTop,
      Integrable (fun X => exceptionalStatistic S b X (fun x => x * ξ x)) (wpProbability G (g i) (n i)) ∧
      |expectedExceptionalStatistic G S b (g i) (n i) (fun x => x * ξ x) -
        expectedSmoothTrace A B W S R (g i) (n i) b d.length (Q i) (fun x => x * ξ x)| ≤
        F * (exp (-(2 * sqrt ε * d.length) * (Q i : ℝ)) *
          huangExpectedPositiveCount G S (g i) (n i) (1/4-ε)) := by
    filter_upwards [hgen,hn.eventually (eventually_ge_atTop 1),
      hQgrows.eventually (eventually_ge_atTop 1),his,hCount] with i hgi hni hQi hsi hci
    have hs : WP.Stable (g i) (n i) := by unfold WP.Stable; omega
    have his' : Integrable (fun X => smoothRemovedTrace A B W S R (g i) (n i) hs X b d.length (Q i)
        (fun x => x * ξ x)) (wpProbability G (g i) (n i)) := by
      simpa only [totalSmoothTrace,dite_eq_left hs] using hsi
    have hb := expected_retained_trace_loss G H A B W S R b d ξ hξ ε F hε hεq hF hbound hw
      (g i) (n i) (Q i) hgi hni hQi hci.1 his'
    simpa only [expectedSmoothTrace,totalSmoothTrace,dite_eq_left hs,mul_assoc] using hb
  refine ⟨hboth.mono (fun _ h => h.1), ?_⟩
  have hdiff : Tendsto (fun i => expectedExceptionalStatistic G S b (g i) (n i)
      (fun x => x * ξ x) / scale i -
      expectedSmoothTrace A B W S R (g i) (n i) b d.length (Q i) (fun x => x * ξ x) / scale i)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hloss
    filter_upwards [hboth,hpos] with i hi hs
    rw [Real.norm_eq_abs, ←sub_div, abs_div, abs_of_pos hs]
    exact (div_le_div_of_nonneg_right hi.2 hs.le).trans_eq (by ring)
  convert hdiff.add hmean using 1
  · funext i
    ring
  · simp only [zero_add]

/-- Smooth multiplier test mean on the literal scale n²/g. The compact
test can be nonzero at the top multiplier a, corresponding to E=0. -/
theorem sublinear_exceptional_smooth_mean {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b) (V : ActualExceptionalRealization G H A b)
    (g n : ℕ → ℕ) (hg : Tendsto g atTop atTop) (hn : Tendsto n atTop atTop)
    (hτ : Tendsto (fun i => (g i : ℝ) / (n i + 1 : ℝ)) atTop atTop)
    (ψ : ℝ → ℝ) (hψ : ExceptionalTest ψ) :
    (∀ᶠ i : ℕ in atTop, Integrable (fun X => exceptionalStatistic S b X ψ /
        ((n i : ℝ)^2 / (g i : ℝ))) (wpProbability G (g i) (n i))) ∧
    Tendsto (fun i => (∫ X, exceptionalStatistic S b X ψ /
        ((n i : ℝ)^2 / (g i : ℝ)) ∂wpProbability G (g i) (n i))) atTop
      (𝓝 (∫ x : AboveOne, ψ x.val ∂((2 : ℝ≥0∞)⁻¹ • V.eta))) := by
  let ξ := testQuotient ψ
  have hξ : ExceptionalTest ξ := testQuotient_exceptional ψ hψ
  have hcancel : (fun x : ℝ => x * ξ x) = ψ := testQuotient_cancel ψ hψ
  have hcancelVal (x : AboveOne) : x.val * ξ x.val = ψ x.val := congrFun hcancel x.val
  have hm := sublinear_exceptional_weighted_test_mean G H A B W D S R b d V
    g n hg hn hτ ξ hξ
  constructor
  · filter_upwards [hm.1] with i hi
    simpa only [hcancel] using hi.div_const ((n i : ℝ)^2 / (g i : ℝ))
  have hcast : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hi : Tendsto (fun i => (n i : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hcast
  have hscale : Tendsto (fun i => (1 + (n i : ℝ)⁻¹)^2) atTop (𝓝 1) := by
    simpa only [add_zero, one_pow] using (hi.const_add 1).pow 2
  have hh := hm.2.mul hscale
  simp only [hcancel,hcancelVal,mul_one] at hh
  have hμ : (∫ x : AboveOne, ψ x.val ∂((2 : ℝ≥0∞)⁻¹ • V.eta)) =
      1 / 2 * ∫ x : AboveOne, ψ x.val ∂V.eta := by
    rw [integral_smul_measure]
    norm_num
  rw [hμ]
  apply hh.congr'
  filter_upwards [hg.eventually (eventually_ge_atTop (1 : ℕ)), hn.eventually (eventually_ge_atTop (1 : ℕ))]
    with i hgi hni
  have hg0 : (g i : ℝ) ≠ 0 := by exact_mod_cast (show g i ≠ 0 by omega)
  have hn0 : (n i : ℝ) ≠ 0 := by exact_mod_cast (show n i ≠ 0 by omega)
  rw [integral_div]
  change expectedExceptionalStatistic G S b (g i) (n i) ψ / ((n i + 1 : ℝ)^2 / g i) *
        (1 + (n i : ℝ)⁻¹)^2 = expectedExceptionalStatistic G S b (g i) (n i) ψ / ((n i : ℝ)^2 / g i)
  field_simp [hg0,hn0,show (n i + 1 : ℝ) ≠ 0 by positivity]

end WP.V5.Spectral.NormalSourceMean
