import Papers.WP.Proof.Spectral.Huang.Sublinear.ActualPolynomial
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.RawCount
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualPolynomial.Complete

/-! The compact low-energy expected count (V.1), with the logarithmic
detector run at the actual genus-to-cusp ratio. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

universe u v w z

namespace WP.V5.Spectral.NormalSourceMean

open WP.External Real Filter MeasureTheory Polynomial DetectorProof

private theorem sublinear_count_bulk (g n Q : ℕ) (τ κ : ℝ)
    (hτ : 1 ≤ τ) (hτg : τ * (n + 1 : ℝ) = (g : ℝ))
    (hQ : (Q : ℝ) ^ 2 ≤ τ) (hκQ : 3 * log τ ≤ κ * Q) :
    ((g : ℝ) + (n : ℝ) * (Q : ℝ) ^ 2) * exp (-κ * Q) ≤
      2 * ((n + 1 : ℝ) ^ 2 / (g : ℝ)) := by
  have hτ0 : 0 < τ := by linarith
  have hg : 0 < (g : ℝ) := by
    rw [← hτg]
    positivity
  have hnum : (g : ℝ) + (n : ℝ) * (Q : ℝ) ^ 2 ≤ 2 * (g : ℝ) := by
    have hb := mul_le_mul hQ (show (n : ℝ) ≤ (n + 1 : ℝ) by linarith)
      (Nat.cast_nonneg n) hτ0.le
    nlinarith only [hb, hτg]
  have he : exp (-κ * Q) ≤ (τ ^ 3)⁻¹ := calc
    _ ≤ exp (-(3 * log τ)) := exp_le_exp.mpr (by linarith)
    _ = _ := by
      rw [exp_neg, show exp (3 * log τ) = τ ^ 3 by simpa using exp_log_power τ hτ0 3]
  calc
    _ ≤ (2 * (g : ℝ)) * (τ ^ 3)⁻¹ :=
      mul_le_mul hnum he (exp_pos _).le (by positivity)
    _ ≤ (2 * (g : ℝ)) * (τ ^ 2)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hτ (by decide : 2 ≤ 3))
    _ = _ := by
      rw [← hτg]
      field_simp [hτ0.ne']

private theorem sublinear_count_removed_mass (g n Q : ℕ) (L : ℝ)
    (hg : 3 ≤ g) (hL : 0 ≤ L) :
    (n : ℝ) / (huangSurfaceArea g n * huangTruncationHeight L Q) ≤
      (n + 1 : ℝ) ^ 2 / (g : ℝ) := by
  have hg3 : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : 0 < (g : ℝ) := by linarith
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have harea : (g : ℝ) ≤ huangSurfaceArea g n := by
    unfold huangSurfaceArea
    calc
      _ ≤ 2 * Real.pi * (g : ℝ) :=
        le_mul_of_one_le_left hg0.le (by linarith [Real.pi_gt_three])
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hY : 1 ≤ huangTruncationHeight L Q := truncationHeight_ge_one L Q hL
  have hden : (g : ℝ) ≤ huangSurfaceArea g n * huangTruncationHeight L Q :=
    harea.trans (le_mul_of_one_le_right (hg0.le.trans harea) hY)
  exact (div_le_div_of_nonneg_left hn hg0 hden).trans
    (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (n : ℝ)]) hg0.le)

private theorem sublinear_actual_compact_low_count_from_raw {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : WP.V5.Local.WPSource.ClassicalWPSource B)
    (Dsrc : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (b : HuangBump) (d : HuangPolynomialData G H A b)
    (ε : ℝ)
    (hRaw : SourceRawCountBound G H A S b d.length ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ᶠ τ : ℝ in atTop, ∀ g n : ℕ, τ = (g : ℝ) / (n + 1 : ℝ) → n₀ ≤ n →
        Integrable (fun X => (huangPositiveCount S X (1 / 4 - ε) : ℝ)) (wpProbability G g n) ∧
        huangExpectedPositiveCount G S g n (1 / 4 - ε) ≤ C * (n + 1 : ℝ) ^ 2 / (g : ℝ) := by
  obtain ⟨κ, C, hκ, hC, Q₀, hQ₀, p, hp, hdetector⟩ := hRaw
  obtain ⟨σ, hσ, hσsmall, n₀, hn₀, htrace⟩ :=
    sublinear_actual_polynomial_trace_fixed_data G H A B W Dsrc b d
  let β := σ / 2
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβσ : β ≤ σ := by dsimp [β]; linarith
  have hβsmall : 2 * β * (↑(3 * d.degreeExponent : ℕ) : ℝ) ≤ 1 := by
    dsimp only [β]
    push_cast
    nlinarith
  have hβtwo : 2 * β ≤ 1 := by
    dsimp only [β]
    have hx : (1 : ℝ) ≤ d.degreeExponent := by exact_mod_cast d.degreeExponent_pos
    have hh := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 3 * σ)
    linarith
  let K : ℝ := 3 / κ
  have hK : 0 < K := by dsimp [K]; positivity
  have hκK : κ * K = 3 := by dsimp [K]; field_simp [hκ.ne']
  have hdegree₀ := (tendsto_log_atTop.const_mul_atTop hK).eventually (eventually_ge_atTop (Q₀ : ℝ))
  refine ⟨C * (4 + 3 * C), by positivity, n₀, hn₀, ?_⟩
  filter_upwards [htrace, sublinear_log_degree_envelope K β hK hβ, hdegree₀,
    sublinear_polynomial_power_budget (3 * (d.coefficientBase : ℝ)) β
      (3 * d.degreeExponent) (by positivity) hβ hβsmall,
    eventually_ge_atTop (3 : ℝ)] with τ htraceτ hdegree hQlarge hcoeff hτ
  intro g n hτeq hn
  let Q := ⌈K * log τ⌉₊
  let V := (n + 1 : ℝ) ^ 2 / (g : ℝ)
  have hQ₀' : Q₀ ≤ Q := by
    have hceil := hQlarge.trans (Nat.le_ceil (K * log τ))
    exact_mod_cast hceil
  have hQ := hQ₀.trans hQ₀'
  have hs : (0 : ℝ) < n + 1 := by positivity
  have hs1 : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hτg : τ * (n + 1 : ℝ) = (g : ℝ) := (eq_div_iff hs.ne').mp hτeq
  have hτ1 : 1 ≤ τ := by linarith
  have hτ0 : 0 < τ := by linarith
  have hg : 3 ≤ g := by
    have h := mul_le_mul hτ hs1 (by norm_num : (0 : ℝ) ≤ 1) hτ0.le
    rw [hτg] at h
    exact_mod_cast (show (3 : ℝ) ≤ g by linarith)
  have hg0 : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hQβ : (Q : ℝ) ≤ τ ^ β := hdegree.2
  have hQσ := hQβ.trans (rpow_le_rpow_of_exponent_le hτ1 hβσ)
  have hQsq : (Q : ℝ) ^ 2 ≤ τ := by
    calc
      _ ≤ (τ ^ β) ^ 2 := pow_le_pow_left₀ (by positivity) hQβ _
      _ = τ ^ (2 * β) := by rw [← rpow_mul_natCast hτ0.le]; congr 1; push_cast; ring
      _ ≤ τ ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hτ1 hβtwo
      _ = _ := rpow_one _
  have hκQ : 3 * log τ ≤ κ * Q := by
    calc
      _ = κ * (K * log τ) := by rw [← mul_assoc, hκK]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hκ.le
  have hpoly := htraceτ g n Q (p Q) hτeq hn hQ hQσ (hp Q hQ₀').1
  have hnorm := huangPolynomialNorm_le b (p Q) C (by linarith [d.multiplier_gt_one]) (hp Q hQ₀').2
  let U : ℝ := ((((3 * d.coefficientBase * Q : ℕ) : ℝ) ^ d.degreeExponent) ^ 3)
  have hU : U ≤ τ := calc
    _ = (((3 * d.coefficientBase * Q : ℕ) : ℝ) ^ (3 * d.degreeExponent)) := by
      dsimp [U]
      rw [← pow_mul, Nat.mul_comm d.degreeExponent]
    _ ≤ (3 * (d.coefficientBase : ℝ) * (Q + 2 : ℝ)) ^ (3 * d.degreeExponent) := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) d.coefficientBase]
    _ ≤ _ := hcoeff Q hQ hQβ
  have hpow : (1 / 2 : ℝ) ^ Q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hscale : 2 * (n + 1 : ℝ) ^ 3 * U / (g : ℝ) ^ 2 ≤ 2 * V := by
    calc
      _ ≤ 2 * (n + 1 : ℝ) ^ 3 * τ / (g : ℝ) ^ 2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hU (by positivity)) (by positivity)
      _ = _ := by rw [hτeq]; dsimp only [V]; field_simp [hg0.ne']
  have hsum : 2 * (n + 1 : ℝ) ^ 3 * U / (g : ℝ) ^ 2 + V * (1 / 2 : ℝ) ^ Q ≤ 3 * V := by
    have hterm := mul_le_of_le_one_right (show 0 ≤ V by dsimp [V]; positivity) hpow
    linarith
  have hpoly' : huangPolynomialRemainder G H A b g n Q (p Q) d.length ≤ 3 * C * V := by
    refine hpoly.trans ?_
    calc
      _ ≤ (2 * (n + 1 : ℝ) ^ 3 * U / (g : ℝ) ^ 2 + V * (1 / 2 : ℝ) ^ Q) * C :=
        mul_le_mul_of_nonneg_left hnorm (by dsimp [U, V]; positivity)
      _ ≤ (3 * V) * C := mul_le_mul_of_nonneg_right hsum (by linarith)
      _ = _ := by ring
  obtain ⟨hintegrable, hcount⟩ := hdetector g n Q hg (by omega) hQ₀'
  have hbulk := sublinear_count_bulk g n Q τ κ hτ1 hτg hQsq hκQ
  have hremoved := sublinear_count_removed_mass g n Q d.length hg (by linarith [d.length_ge_one])
  refine ⟨hintegrable, hcount.trans ?_⟩
  calc
    _ ≤ C * (2 * V + V + 3 * C * V + V) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hbulk le_rfl) hpoly') hremoved)
        (by linarith)
    _ = _ := by dsimp [V]; ring

/-- Equation (V.1) for the actual positive count on the common WP source.
The estimate is uniform as the genus-to-cusp ratio grows. -/
theorem sublinear_actual_compact_low_count {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : WP.V5.Local.WPSource.ClassicalWPSource B)
    (Dsrc : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (ε : ℝ) (hε : 0 < ε) (hquarter : ε < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ᶠ τ : ℝ in atTop, ∀ g n : ℕ, τ = (g : ℝ) / (n + 1 : ℝ) → n₀ ≤ n →
        Integrable (fun X => (huangPositiveCount S X (1 / 4 - ε) : ℝ)) (wpProbability G g n) ∧
        huangExpectedPositiveCount G S g n (1 / 4 - ε) ≤ C * (n + 1 : ℝ) ^ 2 / (g : ℝ) := by
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W Dsrc b
  exact sublinear_actual_compact_low_count_from_raw G H A B W Dsrc S b d ε
    (normal_source_raw_count_detector G H A B W Dsrc S R b d ε hε hquarter)

/-- The original estimate (V.1) through the native J.12 detector, on the
same bounded physical cutoff and WP source. -/
theorem sublinear_actual_compact_low_count_of_native_bruin {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : WP.V5.Local.WPSource.ClassicalWPSource B)
    (Dsrc : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump) (d : HuangPolynomialData G H A b)
    (ε : ℝ) (hε : 0 < ε) (hquarter : ε < 1 / 4)
    (hNative : ActualTraceReview.NativeBruinDetectorSource.{u,v,w,z}
      A B W b d.length ε d.length_ge_one) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ᶠ τ : ℝ in atTop, ∀ g n : ℕ, τ = (g : ℝ) / (n + 1 : ℝ) → n₀ ≤ n →
        Integrable (fun X => (huangPositiveCount S X (1 / 4 - ε) : ℝ)) (wpProbability G g n) ∧
        huangExpectedPositiveCount G S g n (1 / 4 - ε) ≤ C * (n + 1 : ℝ) ^ 2 / (g : ℝ) :=
  sublinear_actual_compact_low_count_from_raw G H A B W Dsrc S b d ε
    (normal_source_raw_count_detector_of_native_bruin G H A B W Dsrc S R b d ε hε hquarter hNative)

end WP.V5.Spectral.NormalSourceMean
