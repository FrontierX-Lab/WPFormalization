import Papers.WP.Proof.Spectral.Huang.OddTrace

/-! The sign survives the fixed-odd-cusp limit, even with no measurable choice
of the labelled cusp count on the input family. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.OriginalDetector

open WP.External CriticalCountProof CriticalMeanProof NormalSourceMean DetectorProof
open Set Filter MeasureTheory Real Polynomial
open scoped _root_.Topology

variable {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
  (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
  (b : HuangBump) (d : HuangPolynomialData G H A b)

theorem odd_fixed_positive (ht : PointwiseOddTrace G H b d.length)
    (E : SourceWeightedExtension G H A b) (n : ℕ) (ho : Odd n)
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) (hPos : ∀ x ∈ Icc 0 (huangMultiplierA b), 0 ≤ ξ x) :
    0 ≤ E.functional n ξ := by
  have hn : 1 ≤ n := by obtain ⟨k, hk⟩ := ho; omega
  obtain ⟨a,ha⟩ := exists_nonnegative_smooth_polynomial_approximation b (2*E.exponent+2) ξ hξ hPos
  obtain ⟨M, hM, hR⟩ := small_orbital_envelope G H A
  obtain ⟨σ,hσ,hsmall,hPoly⟩ :=
    polynomial_trace_of_orbital_envelope G H A b d M hM hR
  let Q := huangPowerDegree σ
  let p (g : ℕ) := a.polynomial (Q g)
  let err (g : ℕ) := huangPolynomialRemainder G H A b g n (Q g) (p g) d.length
  let F (g : ℕ) := E.functional n (fun x => (p g).eval x)
  have hQ := huangPowerDegree_tendsto σ hσ
  have hQ2 := hQ.eventually (eventually_ge_atTop 2)
  have hEnv : ∀ᶠ g : ℕ in atTop, (n+1:ℝ) ≤ M*sqrt (g:ℝ) := by
    exact ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
      hM).eventually (eventually_ge_atTop _)
  have hSig : 2*σ ≤ 1 := by
    have hd : (1:ℝ) ≤ d.degreeExponent := by exact_mod_cast d.degreeExponent_pos
    nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr hd)]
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
  have hF := E.polynomial_functional_tendsto n hn p ξ hξ.1
    (a.jetError ∘ Q) (a.jet_tendsto.comp hQ) (fun g => a.jet_error (Q g))
  obtain ⟨K, hB⟩ := odd_integrated_budget G H A b d ht
  obtain ⟨g₀, _, hprob⟩ := eventually_all_cusps_probability G
  have hApprox := cube_rapid_cost a.error a.error_nonneg (by
    intro k
    obtain ⟨C, hC, hC'⟩ := a.rapid k
    exact ⟨C, zero_le_one.trans hC, hC'⟩) σ hσ
  have hY := truncation_decay d.length σ d.length_ge_one hσ
  have hZ := (hApprox.const_mul K).add
    (hY.const_mul (huangMultiplierA b * a.normBound))
  have hl := (hF.add hErr).add hZ
  simp only [mul_zero, add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_ge_atTop g₀,
    eventually_ge_atTop n, hQ2, huangPowerDegree_square_bound σ hSig]
    with g hg hg₀ hgn hq hqg
  have hg' : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hq' := one_le_two.trans hq
  have hbound := hB ξ hξ g n (Q g) hg ho hgn hq' (by exact_mod_cast hqg) (hprob g hg₀ n) (p g)
    (a.error (Q g)) a.normBound (a.error_nonneg _) (a.degree _ hq') (a.norm _)
    (a.sup_error _) (ha _)
  let φ := huangPolynomialTest b (Polynomial.X * p g)
  let Δ := huangOrbitalExpectation G H g n φ ((Q g : ℝ) * d.length) - huangLeadingOrbital φ
  have h₁ : Δ - F g / (g : ℝ) ≤ err g := by
    have hk : huangCanonicalCoefficients G H A 1 n φ = F g :=
      (E.polynomial_actual n hn (p g)).symm
    rw [← hk]
    exact le_abs_self _
  let Y := truncationHeight d.length (Q g)
  let cost := K * (g : ℝ)^2 * a.error (Q g) + huangMultiplierA b * a.normBound / Y
  have h₂ : 0 ≤ F g / (g : ℝ) + err g + cost := by
    change -cost ≤ Δ at hbound
    linarith only [h₁, hbound]
  have h₃ := mul_nonneg hg'.le h₂
  change 0 ≤ F g + (g : ℝ) * err g +
    (K * ((g : ℝ)^3 * a.error (Q g)) + huangMultiplierA b * a.normBound * ((g : ℝ) / Y))
  refine h₃.trans_eq ?_
  dsimp only [cost]
  rw [mul_add, mul_add, mul_div_cancel₀ _ hg'.ne']
  ring

end WP.V5.Spectral.OriginalDetector
