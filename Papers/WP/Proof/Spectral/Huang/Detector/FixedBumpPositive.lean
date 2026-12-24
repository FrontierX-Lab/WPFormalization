import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualRadon.PositiveApproximation
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualRadon.FixedCuspRates
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalPolynomialFixedData
import Papers.WP.Proof.Spectral.Huang.Mean.WeightedCorrectionTransport
import Papers.WP.Proof.Spectral.Huang.Mean.PolynomialTraceRemainder
import Papers.WP.Proof.Spectral.Huang.Mean.EventualProbability
import Papers.WP.Proof.Spectral.CriticalMatching.GenusReindex.SequenceExtension

/-! Positivity of the original weighted correction obtained from the actual positive
polynomial traces and their expected remainder, on the common marked source. -/

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.OriginalDetector

open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open CriticalCountProof CriticalMeanProof NormalSourceMean DetectorProof
open Set Filter MeasureTheory Real Polynomial
open scoped _root_.Topology

/-- At fixed cusp number only one positive square-root envelope is needed.
Reserve half of the genus for each of the two terms in the additive domain. -/
theorem small_orbital_envelope {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H) :
    ∃ M : ℝ, 0 < M ∧ OrbitalEnvelope G H A M := by
  let C := originalExpansionConstant G H A
  have hC : 8 ≤ C := (originalExpansionConstant_spec G H A).1
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  let M : ℝ := sqrt (1 / (2 * (C : ℝ)))
  let θ : ℝ := 1 / (4 * (C : ℝ))
  have hM : 0 < M := by unfold M; positivity
  have hθ : 0 < θ := by unfold θ; positivity
  have hθC : θ * C < 1 / 2 := by unfold θ; field_simp; linarith
  refine ⟨M, hM, θ, hθ, C, by omega, ?_⟩
  filter_upwards [critical_record_genus_domain_nat (2 * M) θ C (by positivity) hθC,
    eventually_ge_atTop 3] with g hdom hg
  intro n R f T Z hf hn hR
  have hdouble : ((2 * n + 1 : ℕ) + 1 : ℝ) ≤ 2 * M * sqrt g := by
    push_cast
    linarith
  have htail := hdom (2 * n + 1) (huangOrder R T) hdouble hR
  have hcusp : (C : ℝ) * (n + 1 : ℝ)^2 ≤ g / 2 := by
    calc
      _ ≤ (C : ℝ) * (M * sqrt g)^2 := by gcongr
      _ = g / 2 := by
        unfold M
        rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (Nat.cast_nonneg g)]
        field_simp
  apply actualLimitCoefficients_original_expansion G H A g n R f T Z hg hf
  change (C : ℝ) * (n + 1 : ℝ)^2 + ((C * huangOrder R T : ℕ) : ℝ)^C * (n + 1 : ℝ) ≤ g
  push_cast at htail ⊢
  linarith

variable {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
  (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (b : HuangBump) (d : HuangPolynomialData G H A b)

private def expectedRemovedPolynomialTrace (g n Q : ℕ) (p : Polynomial ℝ) : ℝ :=
  if hg : 3 ≤ g then
    ∫ X, actualRemovedTrace A B W g n (by unfold WP.Stable; omega) X b Q p d.length
      ∂wpProbability G g n
  else 0

private theorem expected_removed_polynomial_trace_nonneg (g n Q : ℕ) (p : Polynomial ℝ)
    (hn : 1 ≤ n) (hp : ∀ x ∈ Icc 0 (huangMultiplierA b), 0 ≤ (Polynomial.X * p).eval x) :
    0 ≤ expectedRemovedPolynomialTrace G H A B W b d g n Q p := by
  unfold expectedRemovedPolynomialTrace
  split_ifs with hg
  · apply integral_nonneg
    intro X
    exact actual_removed_trace_nonnegative_of_polynomial A B W g n Q
      (by unfold WP.Stable; omega) hn X b p d.length (zero_le_one.trans d.length_ge_one) hp
  · exact le_rfl

private theorem expected_removed_polynomial_trace_error (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ)
    (m : ℕ) (a : SmoothPolynomialApproximation b m ξ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ g : ℕ in atTop, ∀ n Q : ℕ, 1 ≤ n → 1 ≤ Q →
      |expectedRemovedPolynomialTrace G H A B W b d g n Q (a.polynomial Q) -
        firstCorrection G H A n (huangPolynomialTest b (Polynomial.X * a.polynomial Q))/(g:ℝ)| ≤
        K*(((g:ℝ)+(n:ℝ)*(Q:ℝ)^2)*a.error Q) +
        huangPolynomialRemainder G H A b g n Q (a.polynomial Q) d.length +
        (huangMultiplierA b*a.normBound)*((n:ℝ)/(surfaceArea g n*truncationHeight d.length Q)) := by
  obtain ⟨K,hK,hBudget⟩ := polynomial_trace_remainder_budget G H A B W b d
  obtain ⟨g₀,_,hprob⟩ := eventually_all_cusps_probability G
  refine ⟨K,zero_le_one.trans hK,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℕ),eventually_ge_atTop g₀] with g hg hg₀
  intro n Q hn hQ
  simpa only [expectedRemovedPolynomialTrace,dite_eq_left hg,mul_assoc] using
    hBudget ξ hξ g n Q hg hn hQ (hprob g hg₀ n) (a.polynomial Q) (a.error Q) a.normBound
      (a.error_nonneg Q) (a.degree Q hQ) (a.norm Q) (a.sup_error Q)

include W d in
theorem fixed_cusp_weighted_positive_of_polynomial_trace
    (E : SourceWeightedExtension G H A b) (n : ℕ) (hn : 1 ≤ n)
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) (hPos : ∀ x ∈ Icc 0 (huangMultiplierA b), 0 ≤ ξ x) :
    0 ≤ E.functional n ξ := by
  obtain ⟨a,ha⟩ := exists_nonnegative_smooth_polynomial_approximation b (2*E.exponent+2) ξ hξ hPos
  obtain ⟨M, hM, hR⟩ := small_orbital_envelope G H A
  obtain ⟨σ,hσ,hsmall,hPoly⟩ :=
    polynomial_trace_of_orbital_envelope G H A b d M hM hR
  let Q := huangPowerDegree σ
  let p (g : ℕ) := a.polynomial (Q g)
  let err (g : ℕ) := huangPolynomialRemainder G H A b g n (Q g) (p g) d.length
  let corr (g : ℕ) := (n:ℝ)/(surfaceArea g n*truncationHeight d.length (Q g))
  let f (g : ℕ) := (g:ℝ)* expectedRemovedPolynomialTrace G H A B W b d g n (Q g) (p g)
  let F (g : ℕ) := E.functional n (fun x => (p g).eval x)
  have hQ := huangPowerDegree_tendsto σ hσ
  have hQ2 := hQ.eventually (eventually_ge_atTop 2)
  have hEnv : ∀ᶠ g : ℕ in atTop, (n+1:ℝ) ≤ M*sqrt (g:ℝ) := by
    exact ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
      hM).eventually (eventually_ge_atTop _)
  have hSig : 2*σ ≤ 1 := by
    have hd : (1:ℝ) ≤ d.degreeExponent := by exact_mod_cast d.degreeExponent_pos
    nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr hd)]
  have hApprox : Tendsto (fun g : ℕ => (g:ℝ)*(((g:ℝ)+(n:ℝ)*(Q g:ℝ)^2)*a.error (Q g)))
      atTop (𝓝 0) := by
    have h := (huang_approximation_power_cost a σ hσ).const_mul (n+1:ℝ)
    rw [mul_zero] at h
    apply squeeze_zero' (Eventually.of_forall (fun g => mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (a.error_nonneg (Q g))))) _ h
    filter_upwards [huangPowerDegree_square_bound σ hSig] with g hg
    have he : (g:ℝ)+(n:ℝ)*(Q g:ℝ)^2 ≤ (n+1:ℝ)*g := by
      nlinarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) n)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (a.error_nonneg _))
      (Nat.cast_nonneg _)).trans_eq (by ring)
  have hErr : Tendsto (fun g : ℕ => (g:ℝ)*err g) atTop (𝓝 0) := by
    have h := (fixed_cusp_scaled_error σ hσ d.coefficientBase d.degreeExponent n
      (by linarith : 3*σ*d.degreeExponent < 1)).const_mul a.normBound
    rw [mul_zero] at h
    apply squeeze_zero' (Eventually.of_forall (fun g => mul_nonneg
      (by positivity) (abs_nonneg _))) _ h
    filter_upwards [hPoly,hQ2,hEnv] with g hPol hgQ hE
    have he := hPol n (Q g) (p g) a.normBound hn hgQ (huangPowerDegree_upper σ g) hE
      (a.degree _ (one_le_two.trans hgQ)) (a.norm _)
    exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq (by ring)
  have hCorr := fixed_cusp_scaled_cutoff d.length (zero_lt_one.trans_le d.length_ge_one) n Q hQ
  obtain ⟨K,_,hBudget⟩ := expected_removed_polynomial_trace_error G H A B W b d ξ hξ _ a
  have hCost := ((hApprox.const_mul K).add hErr).add
    (hCorr.const_mul (huangMultiplierA b*a.normBound))
  simp only [mul_zero,add_zero] at hCost
  have hDiff : Tendsto (fun g => f g-F g) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hCost
    filter_upwards [eventually_ge_atTop (3:ℕ),hQ2,hBudget] with g hg hgQ hBud
    have hg₀ : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
    have h := hBud n (Q g) hn (one_le_two.trans hgQ)
    have hk :
        firstCorrection G H A n (huangPolynomialTest b (Polynomial.X * a.polynomial (Q g))) = F g :=
      (E.polynomial_actual n hn (p g)).symm
    rw [hk] at h
    rw [Real.norm_eq_abs]
    have he : f g-F g =
        (g:ℝ)*(expectedRemovedPolynomialTrace G H A B W b d g n (Q g) (p g)-F g/(g:ℝ)) := by
      dsimp [f]
      field_simp [hg₀.ne']
    rw [he,abs_mul,abs_of_pos hg₀]
    refine (mul_le_mul_of_nonneg_left h hg₀.le).trans_eq ?_
    dsimp only [err,corr]
    ring
  have hF := E.polynomial_functional_tendsto n hn p ξ hξ.1
    (a.jetError ∘ Q) (a.jet_tendsto.comp hQ) (fun g => a.jet_error (Q g))
  have hlim : Tendsto f atTop (𝓝 (E.functional n ξ)) := by
    convert hDiff.add hF using 1
    · funext g; ring
    · simp
  apply ge_of_tendsto hlim
  exact Eventually.of_forall fun g => mul_nonneg (Nat.cast_nonneg _)
    (expected_removed_polynomial_trace_nonneg G H A B W b d g n (Q g) (p g) hn (ha (Q g)))

end WP.V5.Spectral.OriginalDetector
