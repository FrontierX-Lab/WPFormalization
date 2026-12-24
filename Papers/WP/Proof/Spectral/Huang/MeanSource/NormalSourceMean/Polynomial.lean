import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Monomial
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualPolynomial.Complete
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalPolynomialFixedData

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.NormalSourceMean
open WP.External Real Filter Finset Polynomial MeasureTheory
open scoped _root_.Topology

theorem critical_actual_polynomial_trace_fixed_data {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : WP.V5.Local.WPSource.ClassicalWPSource Bsrc)
    (Dsrc : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource Wsrc A.bordered) (b : HuangBump)
    (d : HuangPolynomialData G H A b) :
    ∀ M : ℝ, 0 < M → ∃ σ : ℝ, 0 < σ ∧ 3 * σ * d.degreeExponent < 1 / 2 ∧
      ∀ᶠ g : ℕ in atTop, ∀ (n Q : ℕ) (p : Polynomial ℝ) (Z : ℝ),
        1 ≤ n → 2 ≤ Q → (Q : ℝ) ≤ (g : ℝ) ^ σ →
        (n + 1 : ℝ) ≤ M * sqrt g → (Polynomial.X * p).natDegree ≤ Q →
        HuangPolynomialBound b p Z →
        huangPolynomialRemainder G H A b g n Q p d.length ≤
          criticalPolynomialError d.coefficientBase d.degreeExponent g n Q * Z := by
  let L := d.length
  let B := d.bound
  let C₀ := d.coefficientBase
  let D₀ := d.degreeExponent
  have hL : 1 ≤ L := d.length_ge_one
  have hB : 0 ≤ B := d.bound_nonneg
  have hC₀ : 1 ≤ C₀ := d.coefficientBase_pos
  have hD₀ : 1 ≤ D₀ := d.degreeExponent_pos
  have htest := d.convolution_tests
  have htransfer := d.transfer
  intro M hM
  obtain ⟨θ, hθ, D, hD, hmonomial⟩ :=
    critical_actual_monomial_error G H A Bsrc Wsrc Dsrc b M L B hM hL hB htest
  let C := max (3 * C₀) D₀
  obtain ⟨σ, hσ, hsmall⟩ := exists_between (show (0 : ℝ) <
    min θ (min (1 / (16 * ((D : ℝ) + 1))) (1 / (8 * ((C : ℝ) + 1)))) by positivity)
  have hσθ : σ < θ := (lt_min_iff.mp hsmall).1
  have hσD : 4 * σ * D < 1 / 2 := by
    have hh := (lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * ((D : ℝ) + 1))).mp
      (lt_min_iff.mp (lt_min_iff.mp hsmall).2).1
    nlinarith
  have hσC : σ * C < 1 / 8 := by
    have hh := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * ((C : ℝ) + 1))).mp
      (lt_min_iff.mp (lt_min_iff.mp hsmall).2).2
    nlinarith
  have hσD₀ : 3 * σ * D₀ < 1 / 2 := by
    have hd : (D₀ : ℝ) ≤ C := by exact_mod_cast (show D₀ ≤ C from le_max_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left hd hσ.le]
  refine ⟨σ, hσ, hσD₀, ?_⟩
  have hterminal := (tendsto_natCast_atTop_atTop :
    Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop).eventually
    (critical_polynomial_terminal M σ D hM hσ hσD)
  filter_upwards [hmonomial, hterminal,
    critical_degree_support_domain L θ σ hL hσθ,
    critical_canonical_coefficient_ratio M σ C₀ D₀ hM hC₀ hD₀ (by dsimp [C] at hσC; linarith),
    eventually_ge_atTop 3] with g hmono hterm hsupport hratio hg
  intro n Q p Z hn hQ hQg hnM hdeg hnorm
  let q := Q + 2
  let E : ℝ := ((D * q : ℕ) : ℝ) ^ (D * q) / (g : ℝ) ^ q * (n + 1 : ℝ) ^ q
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hmonobound : ∀ j : ℕ, 1 ≤ j → j ≤ Q →
      huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n Q
        (huangConvolutionTest b j) ((j : ℝ) * L) ≤ (g : ℝ) * E := by
    intro j hj hjQ
    have hh := hmono n q j (by dsimp [q]; omega) hj (by dsimp [q]; omega) hnM (hsupport Q hQ hQg)
    have hqR : q - 2 = Q := by dsimp [q]; omega
    rw [hqR] at hh
    apply hh.trans_eq
    have hp : (g : ℝ) ^ q = (g : ℝ) ^ (q - 1) * g := by
      have he : q - 1 + 1 = q := by dsimp [q]
      simpa only [he] using (pow_succ (g : ℝ) (q - 1))
    dsimp [E]
    rw [hp]
    field_simp [hg0.ne']
  have hraw := htransfer g n Q p Z E hg hn (by omega) hdeg hnorm hE
    (hratio n Q (by omega) hnM hQg) hmonobound
  have ht := hterm Q hQ hQg (n + 1) (by positivity) hnM
  have herr : (7 : ℝ) ^ Q * (g : ℝ) * E ≤
      (n + 1 : ℝ) ^ 2 / (g : ℝ) * (1 / 2 : ℝ) ^ Q := by
    calc
      _ = ((n + 1 : ℝ) ^ 2 / (g : ℝ)) *
          ((7 : ℝ) ^ Q * ((D * (Q + 2) : ℕ) : ℝ) ^ (D * (Q + 2)) *
            ((n + 1 : ℝ) / (g : ℝ)) ^ Q) := by
        dsimp [E, q]
        rw [pow_add, pow_add, div_pow]
        field_simp [hg0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  exact hraw.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl herr) hnorm.1)

/-- Equation (15.11) on the original common WP source, with the exact polynomial norm.
The support witness and both coefficient constants come from one source datum. -/
theorem critical_actual_polynomial_trace_norm {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : WP.V5.Local.WPSource.ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered) (b : HuangBump) :
    ∃ L : ℝ, ∃ C₀ D₀ : ℕ, 1 ≤ L ∧ 1 ≤ C₀ ∧ 1 ≤ D₀ ∧
      ∀ M : ℝ, 0 < M → ∃ σ : ℝ, 0 < σ ∧ 3 * σ * D₀ < 1 / 2 ∧
        ∀ᶠ g : ℕ in atTop, ∀ (n Q : ℕ) (p : Polynomial ℝ),
          1 ≤ n → 2 ≤ Q → (Q : ℝ) ≤ (g : ℝ) ^ σ →
          (n + 1 : ℝ) ≤ M * sqrt g → (Polynomial.X * p).natDegree ≤ Q →
          huangPolynomialRemainder G H A b g n Q p L ≤
            criticalPolynomialError C₀ D₀ g n Q * huangPolynomialNorm b p := by
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  refine ⟨d.length, d.coefficientBase, d.degreeExponent, d.length_ge_one,
    d.coefficientBase_pos, d.degreeExponent_pos, ?_⟩
  intro M hM
  obtain ⟨σ, hσ, hsmall, herror⟩ :=
    critical_actual_polynomial_trace_fixed_data G H A B W D b d M hM
  refine ⟨σ, hσ, hsmall, ?_⟩
  filter_upwards [herror] with g hg
  intro n Q p hn hQ hdegree hcusps hpoly
  have ha : 0 ≤ huangMultiplierA b := zero_le_one.trans d.multiplier_gt_one.le
  exact hg n Q p (huangPolynomialNorm b p) hn hQ hdegree hcusps hpoly
    (huangPolynomialBound_norm b p ha)

end WP.V5.Spectral.NormalSourceMean
