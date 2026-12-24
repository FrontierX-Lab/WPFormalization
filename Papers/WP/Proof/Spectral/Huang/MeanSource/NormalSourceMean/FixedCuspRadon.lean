import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.FixedCuspTrace
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualRadon.SupportedRadon
import Papers.WP.Proof.Spectral.Huang.ActualDistribution.OriginalWeightedLemma
import Papers.WP.Proof.Spectral.Huang.PositiveDensityRadon.Uniqueness
import Papers.WP.Proof.Spectral.CriticalMatching.GenusReindex.SequenceExtension
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualPolynomial.Complete

/-! The fixed-cusp Radon restriction in J.11 from actual expected traces. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Spectral.NormalSourceMean

open WP.External WP.V5.Local.WPSource WP.V5.Local.Joint WP.V5.Local.BorderedSource
open CriticalCountProof CriticalMeanProof CriticalMeanSource ActualDistribution PositiveDensityLimit SmoothCertificate
open DetectorProof
open Set MeasureTheory Filter TopologicalSpace
open WP.V5.Task2.CriticalMoving
open scoped _root_.Topology

variable {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (Dsrc : ClassicalBorderedWPSource W A.bordered)
  (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
  (b : HuangBump) (d : HuangPolynomialData G H A b)

include Dsrc S R d in
/-- A fixed-cusp Radon measure, obtained from the actual
constant-removed trace. Its support includes the original endpoint. -/
theorem fixed_cusp_exceptional_radon (E : ActualWeightedExtension G H A b)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ μ : Measure AboveOne, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      μ {x | huangMultiplierA b < x.val} = 0 ∧
      ∀ φ : MultiplierTest, Integrable (fun x : AboveOne => φ x.val) μ ∧
        E.functional n (testQuotient φ) = ∫ x : AboveOne, φ x.val ∂μ := by
  let F := fixed_cusp_functional G H A B W Dsrc b E n hn
  have hF (φ : MultiplierTest) (hφ : ∀ x : ℝ, 0 ≤ φ x) : 0 ≤ F φ := by
    apply fixed_cusp_weighted_positive G H A B W Dsrc S R b d E n hn
      (testQuotient φ) (testQuotient_exceptional φ (multiplier_test_exceptional φ))
    intro x hx
    exact div_nonneg (hφ x) hx.1
  exact supported_radon_of_positive_functional b F hF
    (fixed_cusp_functional_zero_of_germ G H A B W Dsrc b E n hn)

include Dsrc S R d in
/-- Weighted form of the same representation, used for the detector's high part. -/
theorem fixed_cusp_weighted_radon (E : ActualWeightedExtension G H A b)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ μ : Measure AboveOne, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      μ {x | huangMultiplierA b < x.val} = 0 ∧
      ∀ ξ : ℝ → ℝ, ExceptionalTest ξ →
        Integrable (fun x : AboveOne => x.val*ξ x.val) μ ∧
        E.functional n ξ = ∫ x : AboveOne, x.val*ξ x.val ∂μ := by
  obtain ⟨μ,hLoc,hReg,hSupp,hTest⟩ := fixed_cusp_exceptional_radon G H A B W Dsrc S R b d E n hn
  refine ⟨μ,hLoc,hReg,hSupp,?_⟩
  intro ξ hξ
  obtain ⟨φ,hφ,hQuot⟩ := exceptional_weighted_test ξ hξ
  have h := hTest φ
  rw [hQuot,hφ] at h
  exact h

include Dsrc S R d in
/-- The second difference of J.11 is positive by the actual compressed
trace along the critical sequence with cusp density parameter one. -/
theorem critical_second_difference_weighted_positive
    (E : ActualWeightedExtension G H A b) (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ)
    (hNonneg : ∀ x ∈ Icc 0 (huangMultiplierA b), 0 ≤ ξ x) :
    0 ≤ E.functional 3 ξ-2*E.functional 2 ξ+E.functional 1 ξ := by
  let n (g : ℕ) := ⌊Real.sqrt (g : ℝ)⌋₊
  have hRatio : Tendsto (fun g : ℕ => (n g : ℝ)/Real.sqrt (g : ℝ)) atTop (𝓝 1) := by
    simpa only [n,one_mul] using WP.V5.Stage1.GenusReindex.floor_sqrt_critical_ratio 1 zero_le_one
  obtain ⟨a⟩ := ActualMeanCorrection.actual_smooth_polynomial_approximation b (2*E.exponent+2) ξ hξ
  obtain ⟨σ,_hσ,_hInt,hLim⟩ := critical_smooth_trace_to_second_difference G H A B W Dsrc S R b d E
    id n 1 tendsto_id zero_lt_one hRatio ξ hξ a
  have h := ge_of_tendsto hLim (Eventually.of_forall (fun g : ℕ =>
    expected_weighted_smooth_trace_nonneg G H A B W S R b g (n g) (huangPowerDegree σ g)
      d.length ξ hNonneg))
  linarith

include Dsrc S R d in
/-- The physical spectral source constructs the actual positive measure
η₂ with the canonical weighted second-difference pairing. -/
theorem actual_exceptional_realization_of_critical_trace (E : ActualWeightedExtension G H A b) :
    ∃ V : ActualExceptionalRealization G H A b, V.extension = E := by
  let F (n : ℕ) (hn : 1 ≤ n) := fixed_cusp_functional G H A B W Dsrc b E n hn
  let L := F 3 (by decide) - (2 : ℝ) • F 2 (by decide) + F 1 le_rfl
  have hEval (φ : MultiplierTest) : L φ =
      E.functional 3 (testQuotient φ)-2*E.functional 2 (testQuotient φ)+E.functional 1 (testQuotient φ) := by
    rfl
  have hPos (φ : MultiplierTest) (hφ : ∀ x : ℝ, 0 ≤ φ x) : 0 ≤ L φ := by
    rw [hEval]
    exact critical_second_difference_weighted_positive G H A B W Dsrc S R b d E (testQuotient φ)
      (testQuotient_exceptional φ (multiplier_test_exceptional φ)) (fun x hx => div_nonneg (hφ x) hx.1)
  have hZero (φ : MultiplierTest)
      (h : ∀ x ∈ Icc 0 (huangMultiplierA b), testQuotient φ =ᶠ[𝓝 x] (fun _ => 0)) : L φ=0 := by
    have h' (j : ℕ) (hj : 1≤j) : F j hj φ=0 :=
      fixed_cusp_functional_zero_of_germ G H A B W Dsrc b E j hj φ h
    simp [L,h' 1 le_rfl,h' 2 (by decide),h' 3 (by decide)]
  obtain ⟨η,hLoc,hReg,hSupp,hTest⟩ := supported_radon_of_positive_functional b L hPos hZero
  refine ⟨⟨E,η,hLoc,hReg,hSupp,?_⟩,rfl⟩
  intro ξ hξ
  obtain ⟨φ,hφ,hQuot⟩ := exceptional_weighted_test ξ hξ
  have h := hTest φ
  rw [hEval,hQuot,hφ] at h
  exact h

include Dsrc S R d in
/-- The actual trace supplies the canonically characterized exceptional
measure from the same normal bordered WP and polynomial data. -/
theorem exists_actual_exceptional_realization_of_actual_spectrum :
    Nonempty (ActualExceptionalRealization G H A b) := by
  obtain ⟨E⟩ := ActualSourceWeighted.actual_source_weighted_extension G H A B W Dsrc b
  obtain ⟨V,_⟩ := actual_exceptional_realization_of_critical_trace G H A B W Dsrc S R b d E
  exact ⟨V⟩

include Dsrc S R d in
/-- Fixed-cusp Radon existence, support and the printed quadratic local-mass
bound in J.11, all for the canonical weighted functional. -/
theorem fixed_cusp_positive_radon (E : ActualWeightedExtension G H A b) : FixedCuspPositiveRadon E := by
  have hm (n : ℕ) (hn : 1 ≤ n) := fixed_cusp_exceptional_radon G H A B W Dsrc S R b d E n hn
  choose m hLoc hReg hSupport hTest using hm
  let μ (n : ℕ) : Measure AboveOne := if hn : 1 ≤ n then m n hn else 0
  refine ⟨μ,?_,?_⟩
  · intro n hn
    rw [show μ n = m n hn by simp [μ,hn]]
    refine ⟨hLoc n hn,hReg n hn,hSupport n hn,?_⟩
    intro ψ hψ
    let φ : MultiplierTest := ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,hψ⟩
    exact hTest n hn φ
  · intro t ht hta
    let a := huangMultiplierA b
    have ha : 0 ≤ a := zero_le_one.trans (bump_multiplier_gt_one b).le
    obtain ⟨φ,hφ,hOne⟩ := compact_multiplier_smooth_majorant (Icc t a) isCompact_Icc
      (fun _ hx => ht.trans_le hx.1)
    let f := testQuotient φ
    have hf := (testQuotient_exceptional φ (multiplier_test_exceptional φ)).1
    let J := compactDerivativeNorm a (2*E.exponent+2) f
    have hJ := SmoothCertificate.norm_jetBound a ha (2*E.exponent+2) f hf
    refine ⟨E.normConstant*J,mul_nonneg E.normConstant_nonneg hJ.1,?_⟩
    intro n hn
    rw [show μ n = m n hn by simp [μ,hn]]
    obtain ⟨hInt,hVal⟩ := hTest n hn φ
    have hMass := hInt.measure_le_integral
      (Eventually.of_forall (fun x : AboveOne => hφ x))
      (fun (x : AboveOne) (hx : t ≤ x.val ∧ x.val ≤ a) => (hOne x hx).ge)
    have hE := ActualResponse.actual_extension_jet_bound G H A B W Dsrc b E n hn f hf J hJ
    have hIntegralNonneg : 0 ≤ ∫ x : AboveOne, φ x.val ∂(m n hn) :=
      integral_nonneg (fun x => hφ x)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass).trans
      (by rw [ENNReal.toReal_ofReal hIntegralNonneg,← hVal, mul_right_comm];
          exact (le_abs_self _).trans hE)

include B W Dsrc S R in
/-- The original J.11 conclusion with the fixed-cusp restriction supplied
by the actual spectral trace and the canonical WP coefficient expansion,
including the positive second-difference measure. -/
theorem original_weighted_distributions_J11_of_actual_spectrum :
    OriginalWeightedDistributionsJ11 G H A b := by
  obtain ⟨p⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W Dsrc b
  obtain ⟨V⟩ := exists_actual_exceptional_realization_of_actual_spectrum G H A B W Dsrc S R b p
  obtain ⟨p',V',hOrder⟩ := ActualMeanCorrection.actual_huang_common_order_of_realization p V
  exact original_weighted_distributions_J11_of_realization G H A B W Dsrc b p' V' hOrder
    (fixed_cusp_positive_radon G H A B W Dsrc S R b p' V'.extension)

end WP.V5.Spectral.NormalSourceMean
