import Papers.WP.Proof.Spectral.Huang.Polynomial.BumpDictionary
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.MomentSampleGenus
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.SourceMomentEstimate
import Papers.WP.Proof.Spectral.Huang.Polynomial.PolynomialCoefficientLinear

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.CoefficientComposite
open WP.External CriticalCountProof Finset Polynomial Real

/-- Lemma 6.7 uses the actual leading integral and the actual inverse-genus
coefficient at j−1. This definition is independent of any expansion witness. -/
def actualPolynomialMomentCoefficient {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump) (p : Polynomial ℝ) (n j : ℕ) : ℝ :=
  let f := huangPolynomialTest b (Polynomial.X * p)
  shiftedMomentCoefficient (huangLeadingOrbital f) (fun k => huangCanonicalCoefficients G H A k n f) j

/-- Normalize the all-order expansion of the original polynomial test on
its actual support. The exact physical cutoff and N_* stay fixed, and the
monomial coefficient bound pays for the test amplitude at all sample genera. -/
theorem actual_polynomial_moment_at_genus_sample {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump) (p : Polynomial ℝ)
    (L B : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B) (ha : 1 < huangMultiplierA b)
    (ht : ∀ t : ℕ, 1 ≤ t → HuangTest (huangConvolutionTest b t) ((t : ℝ) * L) B)
    (C c : ℕ) (hC : 8 ≤ C) (hc : 2 ≤ c) (hcC : C + 2 ≤ c)
    (hcK : C * (⌈L⌉₊ + 2) + 2 ≤ c) (hBc : B ≤ c) (hE : exp (3 * L) ≤ c)
    (hexp : OriginalOrbitalExpansion G H (huangCanonicalCoefficients G H A) C)
    (Q i g n : ℕ) (hQ : 1 ≤ Q) (hi : 2 ≤ i) (hn : n ≤ i + 1)
    (hdeg : (Polynomial.X * p).natDegree ≤ Q) (hg : momentSampleGenus c Q i ≤ g) :
    |huangOrbitalExpectation G H g n (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * L) /
      (g : ℝ) - ∑ j ∈ Icc 1 (Q + i), actualPolynomialMomentCoefficient G H A b p n j / (g : ℝ) ^ j| ≤
        huangPolynomialNorm b p := by
  let q := Q + i + 1
  let K := ⌈L⌉₊ + 2
  let T := (Q : ℝ) * L
  let ρ := huangOrder (q - 2) T
  let f := huangPolynomialTest b (Polynomial.X * p)
  let N := huangPolynomialNorm b p
  let U := (7 : ℝ) ^ Q * N
  let u : ℝ := (c * q * (n + 1) : ℕ)
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hN : 0 ≤ N := (huangPolynomialBound_norm b p (zero_le_one.trans ha.le)).1
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hρ : ρ ≤ K * q := convolution_order_budget q Q L (by dsimp [q]; omega)
  obtain ⟨hg₃, _, _, hG⟩ := momentSampleGenus_budget c Q i n g hc hQ hi hn hg
  have hG₀ : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hGen : u ^ c ≤ g := (le_mul_of_one_le_left (by positivity : 0 ≤ u ^ c) (by norm_num : (1 : ℝ) ≤ 7)).trans hG
  have hDom : (C : ℝ) * (n + 1 : ℝ) ^ 2 + ((C * ρ : ℕ) : ℝ) ^ C * (n + 1 : ℝ) ≤ g := by
    have hNum := moment_genus_budget C c K ρ q (n + 1) (by omega) hcC (by dsimp [K]; omega)
      hq (by omega) hρ
    have hNumReal : (C : ℝ) * (n + 1 : ℝ) ^ 2 + ((C * ρ : ℕ) : ℝ) ^ C * (n + 1 : ℝ) ≤ u ^ c := by
      dsimp [u]
      exact_mod_cast hNum
    exact hNumReal.trans hGen
  have hSupport : ∀ x, L < |x| → huangBumpConvolution b x = 0 := by
    simpa only [huangConvolutionTest, ite_eq_right (by decide : (1 : ℕ) ≠ 0), Nat.sub_self,
      huangPositiveConvolutionPower, Nat.cast_one, one_mul] using (ht 1 le_rfl).2.2.2.2.2
  have hCoeff := actual_monomial_coefficient_conversion b L (zero_lt_one.trans_le hL) hSupport
    (bump_convolution_integral_one b) Q hQ p hdeg
  have hSupportWithin : (Polynomial.X * p).support ⊆ Icc 1 Q := by
    intro j hj
    have hj' := mem_support_iff.mp hj
    have hj₀ : j ≠ 0 := by
      intro he
      subst j
      exact hj' (by simp [coeff_mul])
    exact mem_Icc.mpr ⟨by omega, (le_natDegree_of_ne_zero hj').trans hdeg⟩
  have hSum : ∑ j ∈ (Polynomial.X * p).support, |(Polynomial.X * p).coeff j| ≤ U :=
    (sum_le_sum_of_subset_of_nonneg hSupportWithin (fun j _ _ => abs_nonneg _)).trans hCoeff
  have hTest : HuangTest f T (U * B) := huangTest_bound_mono
    (polynomial_test_admissible b L B hL₀ hB ht (Polynomial.X * p) Q hdeg)
    (mul_le_mul_of_nonneg_right hSum hB)
  have hRaw := hexp g n (q - 2) f T (U * B) hg₃ hTest hDom
  have hSumEq := normalized_moment_sum (huangLeadingOrbital f)
    (fun k => huangCanonicalCoefficients G H A k n f) (q - 2) (g : ℝ)
  have hOrder : q - 2 + 1 = Q + i := by dsimp [q]; omega
  have hDenOrder : q - 2 + 1 + 1 = q := by dsimp [q]; omega
  have hNumOrder : q - 2 + 2 = q := hDenOrder
  have hAbsorb := moment_numerator_budget C c K ρ q (n + 1) L T B hcK hq (by omega) hρ hB hBc hE
    (mul_le_mul_of_nonneg_right (by dsimp [q]; exact_mod_cast (show Q ≤ Q + i + 1 by omega)) hL₀)
  have hSame :
      |huangOrbitalExpectation G H g n f T / (g : ℝ) -
        ∑ j ∈ Icc 1 (Q + i), actualPolynomialMomentCoefficient G H A b p n j / (g : ℝ) ^ j| =
      huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n (q - 2) f T / (g : ℝ) := by
    unfold actualPolynomialMomentCoefficient
    change |huangOrbitalExpectation G H g n f T / (g : ℝ) -
      ∑ j ∈ Icc 1 (Q + i), shiftedMomentCoefficient (huangLeadingOrbital f)
        (fun k => huangCanonicalCoefficients G H A k n f) j / (g : ℝ) ^ j| = _
    rw [hOrder] at hSumEq
    rw [← hSumEq, ← sub_div, abs_div, abs_of_pos hG₀, huangOrbitalRemainder]
    congr 2
    ring
  rw [hSame]
  calc
    _ ≤ (((C * ρ : ℕ) : ℝ) ^ (C * ρ) / (g : ℝ) ^ (q - 2 + 1) *
      (n + 1 : ℝ) ^ (q - 2 + 2) * exp (3 * T) * (U * B)) / (g : ℝ) :=
      div_le_div_of_nonneg_right hRaw hG₀.le
    _ = ((((C * ρ : ℕ) : ℝ) ^ (C * ρ) * (n + 1 : ℝ) ^ q * exp (3 * T) * B) /
      (g : ℝ) ^ q) * U := by
      rw [hNumOrder, show (g : ℝ) ^ q = (g : ℝ) ^ (q - 2 + 1) * g by
        rw [← pow_succ, hDenOrder]]
      ring
    _ ≤ (u ^ (c * q) / (g : ℝ) ^ q) * U := by
      apply mul_le_mul_of_nonneg_right _ hU
      exact div_le_div_of_nonneg_right (by simpa only [Nat.cast_add, Nat.cast_one] using hAbsorb) (by positivity)
    _ = ((7 : ℝ) ^ Q * u ^ (c * q) / (g : ℝ) ^ q) * N := by dsimp [U]; ring
    _ ≤ N := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (momentSample_remainder_ratio c Q i n g hc hQ hi hn hg) hN

end WP.V5.Spectral.CoefficientComposite
