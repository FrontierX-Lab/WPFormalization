import Papers.WP.Proof.Analysis.Painleve.CCH.PairVolterraMapping
import Papers.WP.Proof.Analysis.Painleve.CCH.PairVolterraAlgebra

/-! Quantitative contraction estimates for the literal analytic-pair map. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory

lemma pairAInput_sub_norm_le {ρ C N : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hC : 0 ≤ C) (hN : 0 ≤ N) {k A₁ A₂ : ℂ → ℂ}
    (hkc : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hA₁ : ContinuousOn A₁ (closedBall (0 : ℂ) ρ))
    (hA₂ : ContinuousOn A₂ (closedBall (0 : ℂ) ρ))
    (hk : ∀ z ∈ closedBall (0 : ℂ) (2 * ρ), ‖k z‖ ≤ C)
    (hA : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖A₁ z - A₂ z‖ ≤ N)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) :
    ‖pairAInput k A₁ z - pairAInput k A₂ z‖ ≤ (C + 1) * N := by
  rw [pairAInput_sub k A₁ A₂ z
    (pairKernelAverage_intervalIntegrable hρ hkc Real.continuous_sqrt.continuousOn hA₁ hz)
    (pairKernelAverage_intervalIntegrable hρ hkc Real.continuous_sqrt.continuousOn hA₂ hz)]
  exact pairAInput_norm_le hρ hρ1 hC hN hk hA hz

lemma pairBInput_sub_norm_le {ρ C N : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hC : 0 ≤ C) (hN : 0 ≤ N) {k F A₁ B₁ A₂ B₂ : ℂ → ℂ}
    (hkc : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hA₁ : ContinuousOn A₁ (closedBall (0 : ℂ) ρ))
    (hB₁ : ContinuousOn B₁ (closedBall (0 : ℂ) ρ))
    (hA₂ : ContinuousOn A₂ (closedBall (0 : ℂ) ρ))
    (hB₂ : ContinuousOn B₂ (closedBall (0 : ℂ) ρ))
    (hk : ∀ z ∈ closedBall (0 : ℂ) (2 * ρ), ‖k z‖ ≤ C)
    (hA : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖A₁ z - A₂ z‖ ≤ N)
    (hB : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖B₁ z - B₂ z‖ ≤ N)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) :
    ‖pairBInput ρ k F A₁ B₁ z - pairBInput ρ k F A₂ B₂ z‖ ≤ ρ * (3 * C + 1) * N := by
  rw [pairBInput_sub ρ k F A₁ B₁ A₂ B₂ z
    (by simpa using pairKernelAverage_intervalIntegrable hρ hkc (w := fun _ => 1) continuousOn_const hB₁ hz)
    (by simpa using pairKernelAverage_intervalIntegrable hρ hkc (w := fun _ => 1) continuousOn_const hB₂ hz)
    (pairAnchorAverage_intervalIntegrable hρ hkc hA₁ hB₁ hz)
    (pairAnchorAverage_intervalIntegrable hρ hkc hA₂ hB₂ hz)]
  exact pairBLinear_norm_le hρ hρ1 hC hN hk hA hB hz

lemma pairNextB_sub_norm_le {ρ C N : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hC : 0 ≤ C) (hN : 0 ≤ N) {k F A₁ B₁ A₂ B₂ : ℂ → ℂ}
    (hka : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * ρ)))
    (hFc : ContinuousOn F (closedBall (0 : ℂ) ρ))
    (hFa : AnalyticOnNhd ℂ F (ball (0 : ℂ) ρ))
    (hA₁ : ContinuousOn A₁ (closedBall (0 : ℂ) ρ))
    (hB₁ : ContinuousOn B₁ (closedBall (0 : ℂ) ρ))
    (hA₂ : ContinuousOn A₂ (closedBall (0 : ℂ) ρ))
    (hB₂ : ContinuousOn B₂ (closedBall (0 : ℂ) ρ))
    (hBa₁ : AnalyticOnNhd ℂ B₁ (ball (0 : ℂ) ρ))
    (hBa₂ : AnalyticOnNhd ℂ B₂ (ball (0 : ℂ) ρ))
    (hk : ∀ z ∈ closedBall (0 : ℂ) (2 * ρ), ‖k z‖ ≤ C)
    (hA : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖A₁ z - A₂ z‖ ≤ N)
    (hB : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖B₁ z - B₂ z‖ ≤ N)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) :
    ‖pairNextB ρ k F A₁ B₁ z - pairNextB ρ k F A₂ B₂ z‖ ≤ 6 * (ρ * (3 * C + 1) * N) := by
  exact halfEulerInverse_lipschitz_closedBall hρ
    (pairBInput_continuousOn hρ.le hρ1 hka.continuousOn hFc hA₁ hB₁)
    (pairBInput_continuousOn hρ.le hρ1 hka.continuousOn hFc hA₂ hB₂)
    (pairBInput_analyticOnNhd hρ hρ1 hka hFa hA₁ hB₁ hBa₁)
    (pairBInput_analyticOnNhd hρ hρ1 hka hFa hA₂ hB₂ hBa₂)
    (fun _ hw => pairBInput_sub_norm_le hρ.le hρ1 hC hN hka.continuousOn
      hA₁ hB₁ hA₂ hB₂ hk hA hB hw) hz

lemma complexSegmentIntegral_zero_sub_norm_le {ρ M : ℝ} (hρ : 0 ≤ ρ) (hM : 0 ≤ M)
    {f g : ℂ → ℂ} (hf : ContinuousOn f (closedBall (0 : ℂ) ρ))
    (hg : ContinuousOn g (closedBall (0 : ℂ) ρ))
    (hb : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖f z - g z‖ ≤ M)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) :
    ‖complexSegmentIntegral f 0 z - complexSegmentIntegral g 0 z‖ ≤ ρ * M := by
  rw [complexSegmentIntegral_zero_eq_kernelAverage, complexSegmentIntegral_zero_eq_kernelAverage,
    ← mul_sub, ← pairKernelAverage_sub (fun _ => 1) (fun _ => 1) f g z
      (pairKernelAverage_intervalIntegrable hρ continuousOn_const continuousOn_const hf hz)
      (pairKernelAverage_intervalIntegrable hρ continuousOn_const continuousOn_const hg hz), norm_mul]
  have hi := pairKernelAverage_norm_le hρ (C := 1) (by norm_num) hM
    (k := fun _ => 1) (w := fun _ => 1) (by intros; norm_num) hb (by intros; norm_num) hz
  have hz' : ‖z‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hz
  simpa only [one_mul] using mul_le_mul hz' hi (norm_nonneg _) hρ

lemma pairNextA_sub_norm_le {ρ C N : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hC : 0 ≤ C) (hN : 0 ≤ N) {k F A₁ B₁ A₂ B₂ : ℂ → ℂ}
    (hka : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * ρ)))
    (hFc : ContinuousOn F (closedBall (0 : ℂ) ρ))
    (hFa : AnalyticOnNhd ℂ F (ball (0 : ℂ) ρ))
    (hA₁ : ContinuousOn A₁ (closedBall (0 : ℂ) ρ))
    (hB₁ : ContinuousOn B₁ (closedBall (0 : ℂ) ρ))
    (hA₂ : ContinuousOn A₂ (closedBall (0 : ℂ) ρ))
    (hB₂ : ContinuousOn B₂ (closedBall (0 : ℂ) ρ))
    (hBa₁ : AnalyticOnNhd ℂ B₁ (ball (0 : ℂ) ρ))
    (hBa₂ : AnalyticOnNhd ℂ B₂ (ball (0 : ℂ) ρ))
    (hk : ∀ z ∈ closedBall (0 : ℂ) (2 * ρ), ‖k z‖ ≤ C)
    (hA : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖A₁ z - A₂ z‖ ≤ N)
    (hB : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖B₁ z - B₂ z‖ ≤ N)
    (qρ : ℂ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) :
    ‖pairNextA ρ k F A₁ B₁ qρ z - pairNextA ρ k F A₂ B₂ qρ z‖ ≤
      6 * (ρ * (3 * C + 1) * N) + 2 * ρ * ((C + 1) * N) := by
  have hρm : (ρ : ℂ) ∈ closedBall (0 : ℂ) ρ := by
    simpa only [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] using le_refl ρ
  have hBN := pairNextB_sub_norm_le hρ hρ1 hC hN hka hFc hFa hA₁ hB₁ hA₂ hB₂
    hBa₁ hBa₂ hk hA hB hρm
  have hi (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) ρ) :=
    complexSegmentIntegral_zero_sub_norm_le hρ.le (M := (C + 1) * N) (by positivity)
      (pairAInput_continuousOn hρ.le hρ1 hka.continuousOn hA₁)
      (pairAInput_continuousOn hρ.le hρ1 hka.continuousOn hA₂)
      (fun _ hx => pairAInput_sub_norm_le hρ.le hρ1 hC hN hka.continuousOn hA₁ hA₂ hk hA hx) hw
  have he : pairNextA ρ k F A₁ B₁ qρ z - pairNextA ρ k F A₂ B₂ qρ z =
      -(pairNextB ρ k F A₁ B₁ ρ - pairNextB ρ k F A₂ B₂ ρ) +
      (complexSegmentIntegral (pairAInput k A₁) 0 z - complexSegmentIntegral (pairAInput k A₂) 0 z) -
      (complexSegmentIntegral (pairAInput k A₁) 0 ρ - complexSegmentIntegral (pairAInput k A₂) 0 ρ) := by
    unfold pairNextA
    ring
  rw [he]
  calc
    _ ≤ ‖-(pairNextB ρ k F A₁ B₁ ρ - pairNextB ρ k F A₂ B₂ ρ) +
      (complexSegmentIntegral (pairAInput k A₁) 0 z - complexSegmentIntegral (pairAInput k A₂) 0 z)‖ +
      ‖complexSegmentIntegral (pairAInput k A₁) 0 ρ - complexSegmentIntegral (pairAInput k A₂) 0 ρ‖ := norm_sub_le _ _
    _ ≤ (‖pairNextB ρ k F A₁ B₁ ρ - pairNextB ρ k F A₂ B₂ ρ‖ +
      ‖complexSegmentIntegral (pairAInput k A₁) 0 z - complexSegmentIntegral (pairAInput k A₂) 0 z‖) +
      ‖complexSegmentIntegral (pairAInput k A₁) 0 ρ - complexSegmentIntegral (pairAInput k A₂) 0 ρ‖ := by
        simpa only [norm_neg] using add_le_add (norm_add_le
          (-(pairNextB ρ k F A₁ B₁ ρ - pairNextB ρ k F A₂ B₂ ρ))
          (complexSegmentIntegral (pairAInput k A₁) 0 z - complexSegmentIntegral (pairAInput k A₂) 0 z))
          (le_refl ‖complexSegmentIntegral (pairAInput k A₁) 0 ρ - complexSegmentIntegral (pairAInput k A₂) 0 ρ‖)
    _ ≤ _ := by nlinarith [hi z hz, hi ρ hρm]

end WP.Analysis.PainleveBorel
