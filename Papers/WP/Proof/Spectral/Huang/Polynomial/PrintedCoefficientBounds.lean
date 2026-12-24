import Papers.WP.Proof.Spectral.Huang.CoefficientSource.SourceCoefficientsComplete
import Papers.WP.Proof.Spectral.Huang.SourceAssociations
import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalCarrierGeometry

/-! Actual canonical coefficients in the source coefficient bounds.
The two source occurrences retain their own quantifier order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped BigOperators
universe u v w z

namespace WP.V5.Spectral
open Set Finset Polynomial WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.CriticalCountProof

/-- The exact (7^Q) bound for the source monomial coefficients,
using the paper's norm of the factor after removing (X). -/
theorem original_huang_monomial_l1_bound (b : HuangBump) (Q : ℕ)
    (p : Polynomial ℝ) (hp : (Polynomial.X * p).natDegree ≤ Q) :
    (∑ j ∈ Icc 1 Q, |(Polynomial.X * p).coeff j|) ≤ 7 ^ Q * huangPolynomialNorm b p := by
  obtain ⟨L, B, hL, _, ha, ht⟩ := actual_bump_tests b
  by_cases hQ : 1 ≤ Q
  · have hSupp : ∀ x, L < |x| → huangBumpConvolution b x = 0 := by
      simpa only [huangConvolutionTest, ite_eq_right (show (1 : ℕ) ≠ 0 by decide),
        Nat.sub_self, huangPositiveConvolutionPower, Nat.cast_one, one_mul]
        using (ht 1 le_rfl).2.2.2.2.2
    exact actual_monomial_coefficient_conversion b L (by linarith) hSupp
      (bump_convolution_integral_one b) Q hQ p hp
  · have hQ₀ : Q = 0 := by omega
    subst Q
    simpa only [Finset.Icc_eq_empty_of_lt (show (0 : ℕ) < 1 by decide), sum_empty,
      pow_zero, one_mul]
      using (huangPolynomialBound_norm b p (by linarith)).1

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (Top : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H Top) (A : AmbientRealization H)
  (AC : AmbientCurveCompatibility A Top) (SB : SourceBundle A AC.complete_domain)
  (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource Slices M)

include MI N in
/-- The source sublinear coefficient bound at the actual canonical inverse-genus
coefficients. The common original cut realization is constructed in the proof.
Both constants precede the cusp count, polynomial degree and coefficient order. -/
theorem original_sublinear_huang_coefficient_bound (b : HuangBump) :
    ∃ C₀ D₀ : ℕ, 2 ≤ C₀ ∧ 2 ≤ D₀ ∧
      ∀ (j Q n : ℕ) (p : Polynomial ℝ), 2 ≤ j → 1 ≤ Q → 1 ≤ n →
        (Polynomial.X*p).natDegree ≤ Q →
        |actualLimitCoefficients G H (j-1) n (huangPolynomialTest b (Polynomial.X*p))| ≤
          (n+1 : ℝ)^j * (((C₀*(Q+j) : ℕ) : ℝ)^(D₀*j)) * huangPolynomialNorm b p := by
  let C := TypedCarrier.originalHuangCarrierGeometryOfNativeCuts A AC.complete_domain
    W₀ Slices M N Top MI AC.simple_iff
  obtain ⟨C₀,D₀,hC,hD,hBound⟩ :=
    Classical.actual_source_coefficient_norm G H C SB W₀ ⟨Slices, N⟩ b
  obtain ⟨L,B,_,_,ha,_⟩ := actual_bump_tests b
  refine ⟨max 2 C₀,max 2 D₀,le_max_left _ _,le_max_left _ _,?_⟩
  intro j Q n p hj hQ hn hp
  have hNorm : 0 ≤ huangPolynomialNorm b p :=
    (huangPolynomialBound_norm b p (by linarith)).1
  have hBase : (1 : ℝ) ≤ ((C₀*(Q+j) : ℕ) : ℝ) := by
    have hPos : 0 < C₀*(Q+j) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast (show 1 ≤ C₀*(Q+j) by omega)
  have hBase' : (((C₀*(Q+j) : ℕ) : ℝ)) ≤ (((max 2 C₀*(Q+j) : ℕ) : ℝ)) := by
    exact_mod_cast Nat.mul_le_mul_right (Q+j) (le_max_right 2 C₀)
  have hPow : (((C₀*(Q+j) : ℕ) : ℝ)^(D₀*j)) ≤
      (((max 2 C₀*(Q+j) : ℕ) : ℝ)^(max 2 D₀*j)) :=
    (pow_le_pow_right₀ hBase (Nat.mul_le_mul_right j (le_max_right 2 D₀))).trans
      (pow_le_pow_left₀ (le_trans zero_le_one hBase) hBase' _)
  exact (hBound j Q n p hj hQ hn hp).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by positivity)) hNorm)

include MI N in
/-- The inverse-genus coefficient of the native WP expectation is polynomial in
the cusp count, including zero. The carrier is fixed by the same marked cuts. -/
theorem native_huang_cusp_polynomiality (j : ℕ) (hj : 1 ≤ j) (f : HuangTestSpace) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ j + 1 ∧ ∀ n : ℕ,
      q.eval (n : ℝ) = actualLimitCoefficients G H j n f := by
  let C := TypedCarrier.originalHuangCarrierGeometryOfNativeCuts A AC.complete_domain
    W₀ Slices M N Top MI AC.simple_iff
  exact NormalBorderedRetained.sourceCuspPolynomiality_of_shifted_and_nonseparating
    G H C SB W₀ ⟨Slices, N⟩
    (fun i _ x hx =>
      LeadingPantsVolumeProof.nonseparatingVolumeCoefficient_cusp_polynomial G i x hx.le)
    (fun h δ a k i x hk _ hd hx =>
      LeadingPantsVolumeProof.localShiftedCoefficient_cusp_polynomial G h δ a k i x hk hd hx)
    j hj f


include MI N in
/-- The original coefficient bounds with the same witness for the geometric
moment estimate and the exponent D₀ = 2 c_f + 4. The carrier is built from
the same native cuts and bordered WP slices as the actual expectation. -/
theorem original_huang_coefficient_bounds_with_geometric_moments (b : HuangBump) :
    ∃ L B : ℝ, 1 ≤ L ∧ 0 ≤ B ∧ 1 < huangMultiplierA b ∧
      (∀ t : ℕ, 1 ≤ t → HuangTest (huangConvolutionTest b t) ((t : ℝ) * L) B) ∧
      ∃ C₀ cf : ℕ, 2 ≤ C₀ ∧ 2 ≤ cf ∧
        (∀ g n q t : ℕ, 1 ≤ t → t < q → (((cf * q * (n + 1) : ℕ) : ℝ) ^ cf ≤ g) →
          |huangOrbitalExpectation G H g n (huangConvolutionTest b t) ((t : ℝ) * L) / (g : ℝ) -
            ∑ j ∈ Icc 1 (q - 1),
              CoefficientComposite.shiftedMomentCoefficient
                (huangLeadingOrbital (huangConvolutionTest b t))
                (fun i => actualLimitCoefficients G H i n (huangConvolutionTest b t)) j /
                (g : ℝ) ^ j| ≤
            (((cf * q * (n + 1) : ℕ) : ℝ) ^ (cf * q)) / (g : ℝ) ^ q) ∧
        (∀ (Q : ℕ) (p : Polynomial ℝ), (Polynomial.X * p).natDegree ≤ Q →
          (∑ t ∈ Icc 1 Q, |(Polynomial.X * p).coeff t|) ≤ 7 ^ Q * huangPolynomialNorm b p) ∧
        (∀ (j Q n : ℕ) (p : Polynomial ℝ), 2 ≤ j → 1 ≤ Q →
          (Polynomial.X * p).natDegree ≤ Q →
          |actualLimitCoefficients G H (j - 1) n (huangPolynomialTest b (Polynomial.X * p))| ≤
            (n + 1 : ℝ) ^ j * (((C₀ * (Q + j) : ℕ) : ℝ) ^ ((2 * cf + 4) * j)) *
              huangPolynomialNorm b p) ∧
        (∀ (j Q n : ℕ) (p : Polynomial ℝ), 2 ≤ j → j ≤ 2 * Q → 1 ≤ Q →
          (Polynomial.X * p).natDegree ≤ Q →
          |actualLimitCoefficients G H (j - 1) n (huangPolynomialTest b (Polynomial.X * p))| ≤
            (n + 1 : ℝ) ^ j * ((((3 * C₀ * Q : ℕ) : ℝ) ^ (2 * cf + 4)) ^ j) *
              huangPolynomialNorm b p) := by
  let C := TypedCarrier.originalHuangCarrierGeometryOfNativeCuts A AC.complete_domain
    W₀ Slices M N Top MI AC.simple_iff
  -- Use the polynomial law to extend the norm to zero cusps before choosing
  -- the common exponent for moments and the two coefficient bounds.
  obtain ⟨K, hK, hExp⟩ :=
    Classical.actual_source_orbital_expansion G H C SB W₀ ⟨Slices, N⟩
  obtain ⟨C₀, c₀, hC, _, hNorm⟩ :=
    ZeroCuspTransfer.actual_coefficient_norm_all_cusps_of_source_polynomiality
      G H C SB W₀ ⟨Slices, N⟩ (native_huang_cusp_polynomiality Top MI A AC SB W₀ Slices M N) b
  obtain ⟨L, B, hL, hB, ha, ht⟩ := actual_bump_tests b
  obtain ⟨c, hc, hKc, hKL, hBc, hec⟩ :=
    CoefficientComposite.exists_moment_constant K (⌈L⌉₊ + 2) L B
  let cf := max c c₀
  have hcf : c ≤ cf := le_max_left _ _
  have hc' : (c : ℝ) ≤ cf := by exact_mod_cast hcf
  have ha₀ : 0 ≤ huangMultiplierA b := zero_le_one.trans ha.le
  have hM := CoefficientComposite.source_moments_of_expansion G H C b L B K cf hK hL hB ht
    hExp (hKc.trans hcf) (hKL.trans hcf) (hBc.trans hc') (hec.trans hc')
  have hN := CoefficientComposite.coefficient_norm_constant_enlarge G H C b C₀ c₀ cf
    hC (le_max_right _ _) ha₀ hNorm
  exact ⟨L, B, hL, hB, ha, ht, C₀, cf, hC, hc.trans hcf, hM,
    original_huang_monomial_l1_bound b, hN,
    CoefficientComposite.coefficient_AQ_specialization G H C b C₀ cf ha₀ hN⟩

end WP.V5.Spectral
