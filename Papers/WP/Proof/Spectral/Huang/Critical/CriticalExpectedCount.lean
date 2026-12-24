import Papers.WP.Proof.Spectral.Huang.Critical.CriticalPolynomialFixedData
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalLogCountBounds

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral
open WP.External Real Filter Polynomial MeasureTheory
open scoped Topology

/-- v5 Appendix H's new local expected-count bound on the full bounded
critical cusp envelope, for the SAME actual below-quarter Laplacian spectrum.
Both cuspidal and residual multiplicities are included by the realization R.
No expected-count bound or critical law is a field of its input context. -/
theorem critical_actual_expected_count {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : WP.V5.Local.WPSource.ClassicalWPSource B) (S : SpectralGeometry H)
    (R : HuangSpectralRealization G H A S) (b : HuangBump) (M ε : ℝ)
    (hM : 0 < M) (hε : 0 < ε) (hquarter : ε < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g : ℕ in atTop, ∀ n : ℕ,
      1 ≤ n → (n + 1 : ℝ) ≤ M * sqrt g →
      Integrable (fun X => (huangPositiveCount S X (1 / 4 - ε) : ℝ)) (wpProbability G g n) ∧
      huangExpectedPositiveCount G S g n (1 / 4 - ε) ≤ C * (n + 1 : ℝ) ^ 2 / (g : ℝ) := by
  let d := huangClassicalPolynomialData G H A b
  obtain ⟨κ, C, hκ, hC, Q₀, hQ₀, p, hp, hdetector⟩ :=
    huang_classical_raw_count_detector G H A B W S R b d ε hε hquarter
  obtain ⟨σ, hσ, hσD, htrace⟩ := critical_actual_polynomial_trace_fixed_data G H A b d M hM
  have hL : 0 < d.length := lt_of_lt_of_le zero_lt_one d.length_ge_one
  let K : ℝ := 3 / κ + 2 / d.length + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hκK : 3 ≤ κ * K := by
    have hh : 3 / κ ≤ K := by dsimp [K]; have hh := div_pos (by norm_num : (0 : ℝ) < 2) hL; linarith
    have he := (div_le_iff₀ hκ).mp hh
    simpa [mul_comm] using he
  have hLK : 2 ≤ d.length * K := by
    have hh : 2 / d.length ≤ K := by dsimp [K]; have hh := div_pos (by norm_num : (0 : ℝ) < 3) hκ; linarith
    have he := (div_le_iff₀ hL).mp hh
    simpa [mul_comm] using he
  have hconstant : 0 < C * (4 + 2 * C) := by positivity
  refine ⟨C * (4 + 2 * C), hconstant, ?_⟩
  filter_upwards [htrace,
    critical_polynomial_error_relative M σ d.coefficientBase d.degreeExponent hM hσD,
    huangLogDegree_le_rpow K σ hK hσ,
    (huangLogDegree_tendsto K hK).eventually (eventually_ge_atTop Q₀),
    critical_linear_domain_nat M 0 hM (by norm_num), eventually_ge_atTop 3]
    with g htraceg hrelative hdegree hdegree₀ hlinear hg
  intro n hn hnM
  let Q := huangLogDegree K g
  have hQlarge : Q₀ ≤ Q := hdegree₀
  have hQ : 2 ≤ Q := hQ₀.trans hQlarge
  have hQg : (Q : ℝ) ≤ (g : ℝ) ^ σ := hdegree
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
  have hng : n ≤ g := by
    have hh := hlinear n 1 hnM (by simp)
    omega
  have hσ2 : 2 * σ ≤ 1 := by
    have hd : (1 : ℝ) ≤ d.degreeExponent := by exact_mod_cast d.degreeExponent_pos
    have hh := mul_le_mul_of_nonneg_left hd hσ.le
    nlinarith
  have hQ2 : (Q : ℝ) ^ 2 ≤ g := by
    calc
      _ ≤ ((g : ℝ) ^ σ) ^ 2 := by gcongr
      _ = (g : ℝ) ^ (2 * σ) := by rw [← rpow_mul_natCast hg0.le]; congr 1; norm_num; ring
      _ ≤ (g : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hg1 hσ2
      _ = _ := rpow_one _
  have hlog : 0 ≤ log (g : ℝ) := log_nonneg hg1
  have hceil : K * log (g : ℝ) ≤ (Q : ℝ) := Nat.le_ceil _
  have hκQ : 3 * log (g : ℝ) ≤ κ * Q := by
    calc
      _ ≤ (κ * K) * log (g : ℝ) := mul_le_mul_of_nonneg_right hκK hlog
      _ = κ * (K * log (g : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hceil hκ.le
  have hLQ : 2 * log (g : ℝ) ≤ d.length * Q := by
    calc
      _ ≤ (d.length * K) * log (g : ℝ) := mul_le_mul_of_nonneg_right hLK hlog
      _ = d.length * (K * log (g : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hceil hL.le
  have hpoly := htraceg n Q (p Q) C hn hQ hQg hnM (hp Q hQlarge).1 (hp Q hQlarge).2
  have hpolybound : huangPolynomialRemainder G H A b g n Q (p Q) d.length ≤
      (2 * C) * ((n + 1 : ℝ) ^ 2 / (g : ℝ)) := by
    calc
      _ ≤ _ := hpoly
      _ ≤ (2 * (n + 1 : ℝ) ^ 2 / (g : ℝ)) * C :=
        mul_le_mul_of_nonneg_right (hrelative n Q hnM hQg) (by linarith)
      _ = _ := by ring
  have he := critical_count_exponential_bound g n Q κ hg hng hQ2 hκQ
  have he' : ((g : ℝ) + (n : ℝ) * (Q : ℝ) ^ 2) * exp (-κ * Q) ≤
      2 * ((n + 1 : ℝ) ^ 2 / (g : ℝ)) := he.trans_eq (by ring)
  have ht := critical_count_truncation_bound g n Q d.length hg hn hLQ
  obtain ⟨hintegrable, hraw⟩ := hdetector g n Q hg hn hQlarge
  refine ⟨hintegrable, ?_⟩
  calc
    _ ≤ _ := hraw
    _ ≤ C * (2 * ((n + 1 : ℝ) ^ 2 / (g : ℝ)) + ((n + 1 : ℝ) ^ 2 / (g : ℝ)) +
        (2 * C) * ((n + 1 : ℝ) ^ 2 / (g : ℝ)) + ((n + 1 : ℝ) ^ 2 / (g : ℝ))) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add he' le_rfl) hpolybound) ht) (by linarith)
    _ = _ := by ring

end WP.V5.Spectral
