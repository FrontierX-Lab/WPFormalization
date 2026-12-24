import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.MovingPhysicalEta
import Papers.WP.Proof.Spectral.Huang.Mean.MovingRetainedTraceLoss
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.FixedCuspRadon

/-! The original (K.5) smooth moving spectral mean on the actual trace. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof NormalQuadraticWaist
open WP.V5.Spectral.ActualMovingTests WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Spectral.NativeFullAssembly
open WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.HeckeProfileProof
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open Real Filter Polynomial MeasureTheory Set Asymptotics
open scoped _root_.Topology

/-- The actual weighted spectral mean in physical edge coordinates, with the
unscaled moving-profile integral and the original combinatorial coefficient. -/
theorem actual_source_moving_weighted_spectral_mean {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ))) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ (φ : ℝ → ℝ), ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0) →
      (∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 ≤ t → t < a → φ t = 0) →
      (HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T ≤ t → φ t = V) →
      (∀ᶠ g in atTop, Integrable
        (fun X => totalSmoothTrace A B W S R g (n g) X b d.length (huangPowerDegree σ g)
          (fun x => x*actualMovingTraceXi b φ (cuspScale g (n g)) x)) (wpProbability G g (n g))) ∧
      Tendsto (fun g => expectedSmoothTrace A B W S R g (n g) b d.length (huangPowerDegree σ g)
          (fun x => x*actualMovingTraceXi b φ (cuspScale g (n g)) x)-
          ((Nat.choose (n g) 2:ℝ)/(g:ℝ)) * ((1/(4*Real.pi^2)) *
            ∫ y in Ioi (0:ℝ), φ (edgeProfile y/(cuspScale g (n g))^2)))
      atTop (𝓝 0) := by
  obtain ⟨V⟩ := NormalSourceMean.exists_actual_exceptional_realization_of_actual_spectrum G H A B W D S R b d
  have hEta := WP.V5.Spectral.ActualEta.source_actual_exceptional_model_identification G H A b V B W D FS BG J PC
  change V.measureOnReal = physicalModelMultiplierMeasure b at hEta
  obtain ⟨σ,hσ,hBudget⟩ :=
    actual_weighted_moving_trace_asymptotic_eta G H A B W D S R b d V n hc hPos hLog
  refine ⟨σ,hσ,?_⟩
  rintro φ hφ ⟨a,ha,hGap⟩ hTail
  obtain ⟨hInt,hWeight⟩ := hBudget φ hφ ⟨a,ha,hGap⟩ hTail
  refine ⟨hInt,hWeight.congr' ?_⟩
  filter_upwards [hPos] with g hg
  rw [actual_moving_eta_physical_pairing b V hEta φ a _ ha hg hφ hGap]

private theorem moving_smooth_test_majorant (φ : ℝ → ℝ)
    (hφ : ContinuousOn φ (Ici 0)) (a : ℝ) (ha : 0 < a)
    (hGap : ∀ t : ℝ, 0 ≤ t → t < a → φ t = 0)
    (hTail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T ≤ t → φ t = V) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ (⊤:ℕ∞) Φ ∧
      (∀ t : ℝ, 0 ≤ t → t < a/2 → Φ t = 0) ∧
      (∃ V : ℝ, ∀ t : ℝ, a ≤ t → Φ t = V) ∧
      ∀ t : ℝ, 0 ≤ t → |φ t| ≤ Φ t := by
  obtain ⟨B,hB,hBound⟩ := positive_test_bounded φ hφ hTail
  let Φ (t : ℝ) := B*smoothTransition ((t-a/2)/(a/2))
  have hA : 0 < a/2 := div_pos ha (by norm_num)
  have hSmall (t : ℝ) (ht : t < a/2) : Φ t = 0 := by
    dsimp only [Φ]
    rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) hA.le),mul_zero]
  have hLarge (t : ℝ) (ht : a ≤ t) : Φ t = B := by
    dsimp only [Φ]
    rw [smoothTransition.one_of_one_le ((le_div_iff₀ hA).mpr (by linarith)),mul_one]
  have hs : ContDiff ℝ (⊤:ℕ∞) Φ :=
    contDiff_const.mul (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  refine ⟨Φ,hs,fun t _ ht => hSmall t ht,⟨B,hLarge⟩,?_⟩
  intro t ht
  by_cases hta : t < a
  · rw [hGap t ht hta,abs_zero]
    exact mul_nonneg hB.le (smoothTransition.nonneg _)
  · rw [hLarge t (le_of_not_gt hta)]
    exact hBound t ht

/-- The first limit in (K.5) on the original same-source full positive
exceptional spectrum. The weighted trace budget, the actual eta identity of
Proposition 15.5, the physical profile limit and the removal of cusp weights
are all consumed on the same bump and Weil–Petersson source. -/
theorem actual_source_moving_smooth_spectral_mean {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)))
    (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0))
    (a : ℝ) (ha : 0 < a) (hGap : ∀ t : ℝ, 0 ≤ t → t < a → φ t = 0)
    (hTail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T ≤ t → φ t = V) :
    (∀ᶠ g in atTop, Integrable (fun X => exceptionalStatistic S b X
      (fun x => x*actualMovingTraceXi b φ (cuspScale g (n g)) x)) (wpProbability G g (n g))) ∧
    Tendsto (fun g => expectedExceptionalStatistic G S b g (n g)
      (fun x => x*actualMovingTraceXi b φ (cuspScale g (n g)) x)) atTop
      (𝓝 (edgeIntensityConstant*(∫ x in Ioi (0:ℝ), φ x/x^2))) := by
  obtain ⟨V⟩ := NormalSourceMean.exists_actual_exceptional_realization_of_actual_spectrum G H A B W D S R b d
  have hEta := WP.V5.Spectral.ActualEta.source_actual_exceptional_model_identification G H A b V B W D FS BG J PC
  change V.measureOnReal = physicalModelMultiplierMeasure b at hEta
  obtain ⟨σ,hσ,hWeight⟩ := actual_weighted_moving_trace_asymptotic_eta G H A B W D S R b d V n hc hPos hLog
  let c (g : ℕ) := cuspScale g (n g)
  let Q := huangPowerDegree σ
  have hWeighted (θ : ℝ → ℝ) (hθ : ContDiffOn ℝ (⊤:ℕ∞) θ (Ici 0)) (r : ℝ) (hr : 0 < r)
      (hGapθ : ∀ t : ℝ, 0 ≤ t → t < r → θ t = 0)
      (hTailθ : HasCompactSupport θ ∨ ∃ T V : ℝ, ∀ t : ℝ, T ≤ t → θ t = V) :
      (∀ᶠ g in atTop, Integrable (fun X => totalSmoothTrace A B W S R g (n g) X b d.length (Q g)
        (fun x => x*actualMovingTraceXi b θ (c g) x)) (wpProbability G g (n g))) ∧
      Tendsto (fun g => expectedSmoothTrace A B W S R g (n g) b d.length (Q g)
        (fun x => x*actualMovingTraceXi b θ (c g) x)) atTop
        (𝓝 (edgeIntensityConstant*(∫ x in Ioi (0:ℝ), θ x/x^2))) := by
    obtain ⟨hInt,hBudget⟩ := hWeight θ hθ ⟨r,hr,hGapθ⟩ hTailθ
    have hPhys := actual_moving_eta_normalized_pairing_tendsto b V hEta n hc hPos hLog θ r hr hθ hGapθ hTailθ
    refine ⟨hInt,?_⟩
    have h := hBudget.add hPhys
    rw [zero_add] at h
    exact h.congr (fun _ => sub_add_cancel _ _)
  obtain ⟨Φ,hΦ,hGapΦ,hTailΦ,hMajor⟩ := moving_smooth_test_majorant φ hφ.continuousOn a ha hGap hTail
  have hA : 0 < a/2 := div_pos ha (by norm_num)
  have hZero : φ 0 = 0 := hGap _ le_rfl ha
  have hZeroΦ : Φ 0 = 0 := hGapΦ _ le_rfl hA
  have hφW := (hWeighted φ hφ a ha hGap hTail).2
  obtain ⟨hΦInt,hΦLim⟩ := hWeighted Φ hΦ.contDiffOn (a/2) hA hGapΦ
    (Or.inr (let ⟨U,hU⟩ := hTailΦ; ⟨a,U,hU⟩))
  let LΦ := edgeIntensityConstant*(∫ x in Ioi (0:ℝ), Φ x/x^2)
  have hMajorBound := hΦLim.eventually (gt_mem_nhds (lt_add_one LΦ))
  have hTest : ∀ᶠ g in atTop, ExceptionalTest (actualMovingTraceXi b φ (c g)) ∧
      (∀ ell : ℝ, 0 < ell → ell < 1/4 → let x := exceptionalMultiplier b ell
        |x*actualMovingTraceXi b φ (c g) x| ≤ x*actualMovingTraceXi b Φ (c g) x) ∧
      (∀ ell : ℝ, 0 < ell → ell < 1/4 → 1/4-(a/2)*c g^2 < ell →
        let x := exceptionalMultiplier b ell
        x*actualMovingTraceXi b Φ (c g) x = 0) := by
    filter_upwards [hPos] with g hg
    refine ⟨actual_moving_trace_xi_exceptional b φ a (c g) ha hg hφ hGap,?_,?_⟩
    · intro ell hp hq
      dsimp only
      rw [actual_moving_trace_test_eval b φ (c g) ell hZero hp hq,
        actual_moving_trace_test_eval b Φ (c g) ell hZeroΦ hp hq]
      exact hMajor _ (div_nonneg (sub_nonneg.mpr hq.le) (sq_nonneg _))
    · intro ell hp hq hWin
      dsimp only
      rw [actual_moving_trace_test_eval b Φ (c g) ell hZeroΦ hp hq]
      exact hGapΦ _ (div_nonneg (sub_nonneg.mpr hq.le) (sq_nonneg _))
        ((div_lt_iff₀ (sq_pos_of_pos hg)).mpr (by linarith only [hWin]))
  obtain ⟨hInt,hLoss⟩ := actual_moving_unweighting_tendsto_zero G H A B W S R b d.length d.length_ge_one
    σ (a/2) hσ hA n hc hPos hLog (fun g => actualMovingTraceXi b φ (c g)) (fun g => actualMovingTraceXi b Φ (c g))
    hTest hΦInt (LΦ+1) (hMajorBound.mono (fun _ h => h.le))
  refine ⟨hInt,?_⟩
  have h := hLoss.add hφW
  rw [zero_add] at h
  exact h.congr (fun _ => sub_add_cancel _ _)

end WP.V5.Spectral.ActualMeanCorrection
