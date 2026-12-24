import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.Realization
import Papers.WP.Proof.Spectral.Huang.Detector.HuangPolynomialData

/-! The orbital exponent and the order of the weighted distribution can
be fixed together, before the changing tests and their genus sequence. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

universe u v w

namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open Polynomial Set

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : HuangCarrierGeometry G H} {b : HuangBump}

set_option maxHeartbeats 0 in
-- The transfer comparison elaborates the old and enlarged exponents on the same source.
private def increase_polynomial_order (d : HuangPolynomialData G H A b)
    (M : ℕ) (hM : d.degreeExponent ≤ M) : HuangPolynomialData G H A b where
  length := d.length
  bound := d.bound
  coefficientBase := d.coefficientBase
  degreeExponent := M
  length_ge_one := d.length_ge_one
  bound_nonneg := d.bound_nonneg
  multiplier_gt_one := d.multiplier_gt_one
  convolution_tests := d.convolution_tests
  coefficientBase_pos := d.coefficientBase_pos
  degreeExponent_pos := d.degreeExponent_pos.trans hM
  transfer := by
    intro g n Q p Z E hg hn hQ hdeg hnorm hE hNew hMono
    let K : ℝ := ((3*d.coefficientBase*Q:ℕ):ℝ)
    have hNatural : 1≤3*d.coefficientBase*Q :=
      Nat.one_le_iff_ne_zero.mpr (by have := d.coefficientBase_pos; positivity)
    have hK : 1≤K := by
      change (1:ℝ) ≤ ((3*d.coefficientBase*Q:ℕ):ℝ)
      exact_mod_cast hNatural
    have hPower : K^d.degreeExponent≤K^M := pow_le_pow_right₀ hK hM
    have hLo : (n+1:ℝ)*K^d.degreeExponent/(g:ℝ)≤1/2 :=
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPower (by positivity)) (by positivity)).trans hNew
    have hOld := d.transfer g n Q p Z E hg hn hQ hdeg hnorm hE hLo hMono
    apply hOld.trans
    apply mul_le_mul_of_nonneg_right _ hnorm.1
    exact add_le_add
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hK) _) hPower 3) (by positivity))
        (by positivity)) le_rfl

private def increase_weighted_order (V : ActualExceptionalRealization G H A b)
    (M : ℕ) (hM : V.extension.exponent ≤ M) : ActualExceptionalRealization G H A b where
  extension :=
    { V.extension with
      exponent := M
      exponent_pos := V.extension.exponent_pos.trans hM
      continuity := by
        intro n hn φ χ Z hφ hχ hJet
        exact V.extension.continuity n hn φ χ Z hφ hχ
          ⟨hJet.1,fun j hj x hx => hJet.2 j (hj.trans (by omega)) x hx⟩ }
  eta := V.eta
  locallyFinite := V.locallyFinite
  regular := V.regular
  supported := V.supported
  weighted := V.weighted

/-- One common actual coefficient exponent D₀, with the distribution
bound at exactly 2D₀+2. Both data values use the same bump, coefficients,
orbital length and normalized spectral multiplier. -/
theorem actual_huang_common_order_of_realization
    (d : HuangPolynomialData G H A b) (V : ActualExceptionalRealization G H A b) :
    ∃ d' : HuangPolynomialData G H A b, ∃ V' : ActualExceptionalRealization G H A b,
      V'.extension.exponent=d'.degreeExponent := by
  let M := max d.degreeExponent V.extension.exponent
  exact ⟨increase_polynomial_order d M (le_max_left _ _),
    increase_weighted_order V M (le_max_right _ _),rfl⟩

/-- The ordinary realization with one common coefficient and jet exponent. -/
theorem exists_actual_huang_common_order
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) :
    ∃ d : HuangPolynomialData G H A b, ∃ V : ActualExceptionalRealization G H A b,
      V.extension.exponent=d.degreeExponent := by
  obtain ⟨V⟩ := exists_actual_source_exceptional_realization G H A B W D b
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  exact actual_huang_common_order_of_realization d V

end WP.V5.Spectral.ActualMeanCorrection
