import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorExactDegree
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorCountNative
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Detector
import Papers.WP.Proof.Spectral.Huang.PhysicalEnergy.Coordinate

/-! The literal binomial detector and the count of the original
small positive spectrum in Lemma J.12. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.Spectral.ActualTraceReview

open Polynomial Finset Set Real WP.External CriticalCountProof CriticalMeanProof DetectorProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open MultiplierWindow
open MeasureTheory

set_option maxHeartbeats 0 in
-- The nonnegativity and upper bound compare the original binomial sums.
private theorem literal_detector_eval_nonneg_le_one {a theta x : ℝ} (ha : 0 < a)
    {Q : ℕ} (hx : x ∈ Set.Icc 0 a) :
    (detectorPolynomial a theta Q).eval x ∈ Set.Icc 0 1 := by
  let y := a⁻¹ * x
  have hY : 0 ≤ y := mul_nonneg (inv_nonneg.mpr ha.le) hx.1
  have hY₁ : y ≤ 1 := by
    rw [show y = x / a by rw [div_eq_inv_mul]]
    exact (div_le_one ha).2 hx.2
  have hC (j : ℕ) : 0 ≤ (Q.choose j : ℝ) * y ^ j * (1 - y) ^ (Q - j) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hY _))
      (pow_nonneg (sub_nonneg.mpr hY₁) _)
  simp only [detectorPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, eval_sub, eval_one]
  change (∑ j ∈ Finset.Icc (detectorIndex theta Q) Q,
    (Q.choose j : ℝ) * y ^ j * (1 - y) ^ (Q - j)) ∈ Set.Icc 0 1
  refine ⟨Finset.sum_nonneg fun j _ => hC j, ?_⟩
  let F (j : ℕ) := (Q.choose j : ℝ) * y ^ j * (1 - y) ^ (Q - j)
  have hFull : (∑ j ∈ range (Q + 1), F j) = 1 := by
    have he := add_pow y (1 - y) Q
    rw [show y + (1 - y) = 1 by ring, one_pow] at he
    rw [he]
    apply sum_congr rfl
    intro j _
    dsimp [F]
    ring
  exact ((sum_le_sum_of_subset_of_nonneg
    (show Finset.Icc (detectorIndex theta Q) Q ⊆ range (Q + 1) from
      fun j hj => mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))
    (fun j _ _ => hC j))).trans_eq hFull

set_option maxHeartbeats 0 in
-- The separate endpoint evaluation identifies the one surviving binomial term.
private theorem literal_detector_eval_upper {a theta : ℝ} (ha : 0 < a)
    (hθ : theta ∈ Set.Ioo 0 1) {Q : ℕ} (hQ : 1 ≤ Q) :
    (detectorPolynomial a theta Q).eval a = 1 := by
  have hI := (detectorIndex_bounds theta hθ Q hQ).2
  simp only [detectorPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, eval_sub, eval_one,
    inv_mul_cancel₀ ha.ne', sub_self, one_pow, mul_one]
  rw [sum_eq_single Q]
  · simp
  · intro j hJ hj
    have hn : Q - j ≠ 0 := by have := (Finset.mem_Icc.mp hJ).2; omega
    simp [hn]
  · exact fun h => (h (Finset.mem_Icc.mpr ⟨hI, le_rfl⟩)).elim

/-- The closed (zero-cusp) case of the positive trace expansion after
removing the constant. The partial sum is bounded by the same actual
trace for every polynomial positive on the original multiplier. -/
def ClosedPositivePolynomialCompression {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (S : SpectralGeometry H)
    (R : HuangSpectralRealization G H A S) : Prop :=
  ∀ (b : HuangBump) (L : ℝ), 1 ≤ L →
    (∃ T : ℝ, 0 ≤ T ∧ ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) T) →
    ∀ (g Q : ℕ) (hg : 3 ≤ g), 1 ≤ Q → ∀ (q : Polynomial ℝ),
      (Polynomial.X * q).natDegree ≤ Q →
      (∀ x ∈ Set.Icc 0 (huangMultiplierA b), 0 ≤ (Polynomial.X * q).eval x) →
      ∀ (X : G.Moduli g 0 (fun _ => 0)) (t : ℝ) (ht : t < 1 / 4),
        (∑ j ∈ (R.finite_below g 0 X t ht).toFinset,
          exceptionalTerm S b X (fun x => (Polynomial.X * q).eval x) j) ≤
        actualRemovedTrace A B W g 0 (by unfold WP.Stable; omega) X b Q q L

private theorem exp_neg_mul_le_half_of_ceil {c : ℝ} (hc : 0 < c) {Q : ℕ}
    (hQ : ⌈Real.log 2 / c⌉₊ ≤ Q) : Real.exp (-c * Q) ≤ (1 / 2 : ℝ) := by
  have h : Real.log 2 / c ≤ (Q : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hQ)
  have h' := (div_le_iff₀ hc).mp h
  rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
  exact Real.exp_le_exp.mpr (by linarith [h'])

set_option maxHeartbeats 0 in
-- The original conclusion elaborates the fixed-source trace and all scalar thresholds.
/-- The exact detector family, scalar thresholds, pointwise retained count,
and genus-independent response in the printed J.12. -/
abbrev OriginalBinomialDetectorConclusion {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (S : SpectralGeometry H) (b : HuangBump) (L ε : ℝ) : Prop :=
    ∃ κ C F : ℝ, 0 < κ ∧ 0 < C ∧ 0 < F ∧ ∃ Qε : ℕ, 2 ≤ Qε ∧
      ∃ p : ℕ → Polynomial ℝ,
        let a := huangMultiplierA b
        let β := detectorBeta b ε
        1 < β ∧ β < a ∧
        (∀ Q : ℕ, 1 ≤ Q → (p Q).natDegree = Q ∧ (p Q).eval 0 = 0 ∧ (p Q).eval a = 1 ∧
          ∀ x ∈ Set.Icc 0 a, (p Q).eval x ∈ Set.Icc 0 1) ∧
        (∀ Q : ℕ, Qε ≤ Q →
          HuangPolynomialBound b (p Q).divX C ∧
          realPolynomialNorm (p Q).divX ≤ C * Real.exp (-κ * Q) ∧
          (∀ x ∈ Set.Icc β a, 1 - Real.exp (-8 * κ * Q) ≤ (p Q).eval x) ∧
          Real.exp (-8 * κ * Q) ≤ (1 / 2 : ℝ) ∧ Real.exp (-2 * Real.sqrt ε * L * Q) ≤ (1 / 2 : ℝ)) ∧
        (∀ (g n Q : ℕ) (hg : 3 ≤ g), Qε ≤ Q → ∀ X : G.Moduli g n (fun _ => 0),
          (huangPositiveCount S X (1 / 4 - ε) : ℝ) ≤
            4 * actualRemovedTrace A B W g n (by unfold WP.Stable; omega) X b Q (p Q).divX L) ∧
        ∀ n Q : ℕ, 1 ≤ n → Qε ≤ Q →
          |huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (p Q))|≤F * (n + 1 : ℝ) ^ 2

set_option maxHeartbeats 0 in
-- The exact detector proof combines the closed and cusped trace comparisons.
private theorem original_binomial_detector_J12_of_cusped_count {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (hClosed : ClosedPositivePolynomialCompression A B W S R)
    (b : HuangBump) (d : HuangPolynomialData G H A b) (ε : ℝ) (hε : 0 < ε) (hεq : ε < 1 / 4)
    (hResponse : ActualResponse.ActualDetectorResponseBound A b ε)
    (hCusped : ∀ (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n),
      detectorDegreeThreshold b d.length ε ≤ Q → ∀ X : G.Moduli g n (fun _ => 0),
      (huangPositiveCount S X (1 / 4 - ε) : ℝ) ≤
        4 * actualRemovedTrace A B W g n (by unfold WP.Stable; omega) X b Q
          (detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q) d.length) :
    OriginalBinomialDetectorConclusion G H A B W S b d.length ε := by
  let a := huangMultiplierA b
  let θ := detectorTheta b ε
  let κ := detectorKappa b ε
  let Qε := detectorDegreeThreshold b d.length ε
  let p (Q : ℕ) := detectorPolynomial a θ Q
  obtain ⟨hβ, hβa, hθ, hθ₁, hκ, hC, hScalar⟩ := Classical.binomial_scalar b ε hε hεq
  obtain ⟨F, hF, hResp⟩ := hResponse
  have ha : 0 < a := zero_lt_one.trans (bump_multiplier_gt_one b)
  have hθ' : θ ∈ Set.Ioo 0 1 := ⟨hθ, hθ₁⟩
  have hW : detectorWindowDegree b ε ≤ Qε := le_max_left _ _
  have hQε : 2 ≤ Qε := (le_max_left _ _ : 2 ≤ detectorWindowDegree b ε).trans hW
  have hPoly (Q : ℕ) (hQ : 1 ≤ Q) : Polynomial.X * (p Q).divX = p Q :=
    X_mul_detectorQuotient a θ Q (detectorIndex_bounds θ hθ' Q hQ).1
  have hκHalf (Q : ℕ) (hQ : Qε ≤ Q) : Real.exp (-8 * κ * Q) ≤ (1 / 2 : ℝ) := by
    have h := exp_neg_mul_le_half_of_ceil (show 0 < 8 * κ from by positivity)
      ((le_max_left _ _).trans ((le_max_right _ _).trans hQ))
    rw [neg_mul]
    exact h
  have hLHalf (Q : ℕ) (hQ : Qε ≤ Q) : Real.exp (-2 * Real.sqrt ε * d.length * Q) ≤ (1 / 2 : ℝ) := by
    have hL := d.length_ge_one
    have h := exp_neg_mul_le_half_of_ceil (show 0 < 2 * Real.sqrt ε * d.length from by positivity)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
    simpa only [neg_mul] using h
  refine ⟨κ, 2 / (a * θ), F, hκ, hC, hF, Qε, hQε, p, hβ, hβa, ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    exact ⟨detectorPolynomial_natDegree ha.ne' hθ' hQ,
      (Polynomial.coeff_zero_eq_eval_zero _).symm.trans (detectorPolynomial_coeff_zero _ _ _
        (detectorIndex_bounds θ hθ' Q hQ).1), literal_detector_eval_upper ha hθ' hQ,
      fun x hx => literal_detector_eval_nonneg_le_one ha hx⟩
  · intro Q hQ
    have h := hScalar Q (hW.trans hQ)
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2, hκHalf Q hQ, hLHalf Q hQ⟩
  · intro g n Q hg hQ X
    have hQ1 : 1 ≤ Q := by omega
    by_cases hn : 1 ≤ n
    · exact hCusped g n Q hg hn hQ X
    have hZero : n = 0 := by omega
    subst n
    let t := 1 / 4 - ε
    have ht : t < 1 / 4 := by dsimp [t]; linarith
    let f := (R.finite_below g 0 X t ht).toFinset
    have hLower (j : ℕ) (hj : j ∈ f) :
        (1 / 2 : ℝ) ≤ exceptionalTerm S b X (fun x => (Polynomial.X * (p Q).divX).eval x) j := by
      obtain ⟨ell, he, hel⟩ := (Set.Finite.mem_toFinset _).mp hj
      have hp := S.positive X j ell he
      have hell := hel.trans_lt ht
      have hI : exceptionalMultiplier b ell ∈ Set.Icc (detectorBeta b ε) a :=
        ⟨(PhysicalEnergy.multiplier_strictAntiOn b).antitoneOn hell.le ht.le hel,
          (multiplier_range b ell hp).2⟩
      simp only [exceptionalTerm, he, ite_eq_left (And.intro hp hell), hPoly Q hQ1]
      have h := (hScalar Q (hW.trans hQ)).2.2.2.2.2.2 _ hI
      have he2 := hκHalf Q hQ
      linarith only [h, he2]
    have hTrace := hClosed b d.length d.length_ge_one ⟨d.bound, d.bound_nonneg, d.convolution_tests⟩
      g Q hg hQ1 (p Q).divX (by rw [hPoly Q hQ1, detectorPolynomial_natDegree ha.ne' hθ' hQ1])
      (fun x hx => by rw [hPoly Q hQ1]; exact (literal_detector_eval_nonneg_le_one ha hx).1)
      X t ht
    have hSum := sum_le_sum (f := fun _ : ℕ => (1 / 2 : ℝ)) (s := f) hLower
    have hCount : (f.card : ℝ) = (huangPositiveCount S X t : ℝ) := by
      simp only [f, huangPositiveCount, Nat.card_coe_set_eq,
        Set.ncard_eq_toFinset_card _ (R.finite_below g 0 X t ht)]
    rw [sum_const, nsmul_eq_mul, hCount] at hSum
    have hn0 : 0 ≤ (huangPositiveCount S X t : ℝ) := Nat.cast_nonneg _
    change (huangPositiveCount S X t : ℝ) ≤ _
    nlinarith only [hSum, hTrace, hn0]
  · intro n Q hn hQ
    have hQ1 : 1 ≤ Q := by omega
    rw [← hPoly Q hQ1]
    exact (hResp n Q hn (hW.trans hQ)).1

set_option maxHeartbeats 0 in
-- The original trace comparison elaborates the linked spectral and response hypotheses.
/-- Original J.12 with the literal exact-degree detector, both
exponential thresholds, and the original compressed count including
all positive spectral multiplicities. -/
theorem original_binomial_detector_J12 {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (hClosed : ClosedPositivePolynomialCompression A B W S R)
    (b : HuangBump) (d : HuangPolynomialData G H A b) (ε : ℝ) (hε : 0 < ε) (hεq : ε < 1 / 4) :
    OriginalBinomialDetectorConclusion G H A B W S b d.length ε :=
  original_binomial_detector_J12_of_cusped_count G H A B W S R hClosed b d ε hε hεq
    (ActualResponse.actual_degree_independent_detector_response G H A B W D b ε hε hεq)
    (Classical.actual_pointwise_binomial_count G H A B W S R b d.length d.length_ge_one
      ⟨d.bound, d.bound_nonneg, d.convolution_tests⟩ ε hε hεq)

set_option maxHeartbeats 0 in
-- The native comparison uses the original cut, spectral and response data.
/-- The original J.12 assembled from the genuine native spectral data on
each cusped surface. The closed case retains its separate compression
input, and the response is supplied by the original bordered WP source. -/
theorem original_binomial_detector_J12_of_native_bruin {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (hClosed : ClosedPositivePolynomialCompression A B W S R)
    (b : HuangBump) (d : HuangPolynomialData G H A b) (ε : ℝ) (hε : 0 < ε) (hεq : ε < 1 / 4)
    (hNative : NativeBruinDetectorSource.{u, v, w, z} A B W b d.length ε d.length_ge_one) :
    OriginalBinomialDetectorConclusion G H A B W S b d.length ε := by
  apply original_binomial_detector_J12_of_cusped_count G H A B W S R hClosed b d ε hε hεq
    (NormalSourceMean.actual_detector_response_of_fixed_cusp_trace G H A B W D S R b d ε hε hεq)
  intro g n Q hg hn hQ X
  exact actual_cusped_detector_count_of_native_bruin A B W S R g n Q
    (by unfold WP.Stable; omega) hn X b d.length ε d.length_ge_one hε hεq hNative hQ

end WP.V5.Spectral.ActualTraceReview
