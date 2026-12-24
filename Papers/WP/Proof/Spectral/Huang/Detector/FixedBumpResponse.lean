import Papers.WP.Proof.Spectral.Huang.Detector.FixedBumpCutoff
import Papers.WP.Proof.External.Classical.HuangBinomialJetDecay
import Papers.WP.Proof.External.Classical.HuangBinomialScalar
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform quadratic response of the normalized binomial detector. -/
noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.OriginalDetector

open WP.External CriticalCountProof CriticalMeanProof ActualTraceReview ActualResponse
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Task2.CriticalMoving
open Set Real Polynomial Filter
open scoped _root_.Topology

theorem detector_response {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (ε : ℝ) (hε : 0 < ε) (hεq : ε < 1 / 4) :
    ∃ F : ℝ, 0 ≤ F ∧ ∃ Q₀ : ℕ, detectorDegreeThreshold b d.length ε ≤ Q₀ ∧
      ∀ n Q : ℕ, 1 ≤ n → Q₀ ≤ Q →
        |huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b
          (Polynomial.X * detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q))| ≤
          F * (n + 1 : ℝ)^2 := by
  obtain ⟨E⟩ := WeightedExtension.weighted_extension_constructed G H A b
  let a := huangMultiplierA b
  let θ := detectorTheta b ε
  let q := detectorQuotient a θ
  have ha1 : 1 < a := bump_multiplier_gt_one b
  have ha0 : 0 < a := zero_lt_one.trans ha1
  obtain ⟨hβ, _, _, hθ1, _, _, hpoly⟩ := Classical.binomial_scalar b ε hε hεq
  have hat : a * θ = (1 + detectorBeta b ε) / 2 := by
    change a * ((1 + detectorBeta b ε) / (2 * a)) = _
    field_simp [ne_of_gt ha0]
  have htrans : 1 < a * θ := by rw [hat]; linarith
  have htransa : a * θ < a := by nlinarith
  have hθ : 1 / a < θ :=
    (div_lt_iff₀ ha0).mpr (by simpa only [one_mul, mul_comm] using htrans)
  let r₀ : ℝ := (3 + a * θ) / 4
  let r₁ : ℝ := (1 + a * θ) / 2
  let R : ℝ := (1 + 3 * (a * θ)) / 4
  have hr₀ : 1 < r₀ := by dsimp [r₀]; linarith
  have hr₁ : r₀ < r₁ := by dsimp [r₀, r₁]; linarith
  have hrR : r₁ < R := by dsimp [r₁, R]; linarith
  have hra : r₁ < a := by dsimp [r₁]; linarith
  have hR₀ : 0 < R := by dsimp [R]; linarith
  have hRt : R < a * θ := by dsimp [R]; linarith
  obtain ⟨χ, hχ, hχb, hχz, hχ1⟩ := exists_exceptional_cutoff a r₀ r₁ hr₀ hr₁ hra
  let m := E.order
  let L := (2 : ℝ)^m * compactDerivativeNorm a m (fun x => 1 - χ x)
  let U := compactDerivativeNorm a m χ
  have hL : 0 ≤ L := mul_nonneg (by positivity)
    (SmoothCertificate.norm_nonneg a ha0.le m _ (contDiff_const.sub hχ.1))
  have hU : 0 ≤ U := SmoothCertificate.norm_nonneg a ha0.le m χ hχ.1
  obtain ⟨C, γ, hC, hγ, N, _, hj⟩ := Classical.binomial_below_transition_jets
    a θ ha1 hθ hθ1 m R hR₀ hRt
  let z (Q : ℕ) := C * (Q : ℝ)^(2 * m) * exp (-γ * Q)
  have hzlim : Tendsto z atTop (𝓝 0) := by
    have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*m:ℕ) : ℝ) γ hγ).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [z, Function.comp_apply, Real.rpow_natCast, mul_zero, mul_assoc]
      using hh.const_mul C
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hzlim.eventually (gt_mem_nhds zero_lt_one))
  let Q₀ := max (detectorDegreeThreshold b d.length ε) (max N J)
  have hE := E.normConstant_nonneg
  refine ⟨E.normConstant * (L + U), by positivity, Q₀, le_max_left _ _, ?_⟩
  intro n Q hn hQ
  have hQw : detectorWindowDegree b ε ≤ Q :=
    le_trans (le_max_left _ _) ((le_max_left _ _).trans hQ)
  have hQn : N ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans hQ)
  have hQj : J ≤ Q := (le_max_right _ _).trans ((le_max_right _ _).trans hQ)
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun x => (q Q).eval x) := by
    simpa using (q Q).contDiff_aeval (𝕜 := ℝ) (⊤ : ℕ∞)
  have hz : 0 ≤ z Q := by unfold z; positivity
  have hlow := cutoff_low_jet_bound a R r₁ ha0.le hrR χ hχ.1 hχ1 m (q Q) (z Q) hz
    (hj Q hQn)
  have hdiff := E.continuity n hn _ _ (L * z Q) hq (hχ.1.mul hq) (by
    have he : (fun x => (q Q).eval x - χ x * (q Q).eval x) =
        (fun x => (1 - χ x) * (q Q).eval x) := by funext x; ring
    rw [he]
    exact hlow)
  have hhigh := weighted_high_piece E n hn B W d χ hχ (fun x => (hχb x).1)
    (fun x hx => hχz x (hx.trans hr₀.le)) (q Q) (by
      intro x hx
      have hh := hpoly Q hQw
      have he := congrArg (fun p : Polynomial ℝ => p.eval x)
        (X_mul_detectorQuotient a θ Q hh.1)
      simp only [Polynomial.eval_mul, Polynomial.eval_X] at he
      unfold q
      rw [he]
      exact hh.2.2.2.2.2.1 x hx)
  change |firstCorrection G H A n (huangPolynomialTest b (Polynomial.X * q Q))| ≤ _
  rw [← E.polynomial_actual n hn (q Q)]
  have hsmall : L * z Q ≤ L := mul_le_of_le_one_right hL (hJ Q hQj).le
  have htriangle (x y : ℝ) : |x| ≤ |x - y| + |y| := by
    simpa only [sub_add_cancel] using abs_add_le (x - y) y
  refine (htriangle _ _).trans ((add_le_add hdiff hhigh).trans ?_)
  change E.normConstant * (n + 1 : ℝ)^2 * (L * z Q) + E.normConstant * (n + 1 : ℝ)^2 * U ≤ _
  exact (add_le_add (mul_le_mul_of_nonneg_left hsmall (by positivity :
    0 ≤ E.normConstant * (n + 1 : ℝ)^2)) le_rfl).trans_eq (by ring)

end WP.V5.Spectral.OriginalDetector
