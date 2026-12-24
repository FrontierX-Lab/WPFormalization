import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.Supplier
import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Literal
import Papers.WP.Proof.Spectral.Huang.PositiveDensityRadon.Uniqueness

/-! RMK is reused on the produced positive smooth functional. This is
an OWN finite-Q reduction theorem; the final main consumer must discharge
the finite-Q premise by the proved actual supplier. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology
universe u v w z
namespace WP.V5.Spectral.CuspDominated
open WP WP.External WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.V5.Local.Joint
open CriticalCountProof CriticalMeanProof SharpFirstMoment PositiveDensityLimit PositiveDensityRadon
open WP.V5.Task2.CriticalMoving MeasureTheory Set Filter

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : ClassicalBorderedWPSource W A.bordered)
  (Top : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H Top)
  (AC : AmbientCurveCompatibility A.ambient Top)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
include B W D Top MI AC RH

omit B W D Top MI AC RH in
/-- Independence of the auxiliary support length for the SAME critical
orbital scalar used in the actual finite-Q approximation. -/
lemma critical_approximation_cutoff_independent (b : HuangBump)
    (d1 d2 : HuangPolynomialData G H A b) (psi : ℝ → ℝ) (Q : ℕ) :
    WP.V5.Stage1.OrbitalEndpoint.criticalOrbitalFunctional A.bordered
      (huangPolynomialTest b (Polynomial.X * shiftedChebyshevTruncation (huangMultiplierA b)
        (testQuotient psi) (Q+1))) (((Q+1 : ℕ) : ℝ) * d1.length) =
    WP.V5.Stage1.OrbitalEndpoint.criticalOrbitalFunctional A.bordered
      (huangPolynomialTest b (Polynomial.X * shiftedChebyshevTruncation (huangMultiplierA b)
        (testQuotient psi) (Q+1))) (((Q+1 : ℕ) : ℝ) * d2.length) := by
  let p := Polynomial.X * shiftedChebyshevTruncation (huangMultiplierA b)
    (testQuotient psi) (Q+1)
  have hdeg : p.natDegree ≤ Q+1 := SmoothCertificate.times_X_natDegree _ _ _ (by omega)
  have h1 := polynomial_test_admissible b d1.length d1.bound (by linarith [d1.length_ge_one])
    d1.bound_nonneg d1.convolution_tests p (Q+1) hdeg
  have h2 := polynomial_test_admissible b d2.length d2.bound (by linarith [d2.length_ge_one])
    d2.bound_nonneg d2.convolution_tests p (Q+1) hdeg
  exact WP.V5.Stage1.OrbitalEndpoint.criticalOrbitalFunctional_cutoff_independent A.bordered
    (huangPolynomialTest b p) (((Q+1 : ℕ) : ℝ)*d1.length) (((Q+1 : ℕ) : ℝ)*d2.length)
    h1.2.2.2.2.2 h2.2.2.2.2.2

/-- The actual spectral limit does not depend on either genus/cusp sequence.
Both limits are compared to the literal SAME critical orbital approximants. -/
theorem cusp_value_sequence_independent (gs1 ns1 gs2 ns2 : ℕ → ℕ)
    (hg1 : Tendsto gs1 atTop atTop) (hg2 : Tendsto gs2 atTop atTop)
    (hd1 : Tendsto (fun i => (ns1 i : ℝ) / (gs1 i : ℝ)) atTop atTop)
    (hd2 : Tendsto (fun i => (ns2 i : ℝ) / (gs2 i : ℝ)) atTop atTop)
    (b : HuangBump) (phi : MultiplierTest) :
    cuspMultiplierValue S b gs1 ns1 phi = cuspMultiplierValue S b gs2 ns2 phi := by
  obtain ⟨d1, _hc1, m1, hv1, hi1, hl1⟩ := actual_smooth_spectral_Cauchy_from_finite_Q
    A B W D Top MI AC S gs1 ns1 hg1 hd1 b phi (multiplier_test_exceptional phi)
    (actual_finite_Q_reduction A B W S RH b phi (multiplier_test_exceptional phi))
  obtain ⟨d2, _hc2, m2, hv2, hi2, hl2⟩ := actual_smooth_spectral_Cauchy_from_finite_Q
    A B W D Top MI AC S gs2 ns2 hg2 hd2 b phi (multiplier_test_exceptional phi)
    (actual_finite_Q_reduction A B W S RH b phi (multiplier_test_exceptional phi))
  have hv2' := hv2.congr (fun Q => critical_approximation_cutoff_independent
    A b d2 d1 phi Q)
  have hm12 : m1 = m2 := tendsto_nhds_unique hv1 hv2'
  have hprob (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
      (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop) :
      ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G (gs i) (ns i)) := by
    filter_upwards [eventual_cusp_domain gs ns hg hd] with i hi
    exact positive_cusps_probability G (gs i) (ns i) (by unfold WP.Stable; omega) hi.2.1
  have hm1 : cuspMultiplierValue S b gs1 ns1 phi = m1 :=
    (expectation_tendsto_of_L1 (fun i => wpProbability G (gs1 i) (ns1 i)) _
      (hprob gs1 ns1 hg1 hd1) hi1 m1 hl1).limUnder_eq
  have hm2 : cuspMultiplierValue S b gs2 ns2 phi = m2 :=
    (expectation_tendsto_of_L1 (fun i => wpProbability G (gs2 i) (ns2 i)) _
      (hprob gs2 ns2 hg2 hd2) hi2 m2 hl2).limUnder_eq
  exact hm1.trans (hm12.trans hm2.symm)

end WP.V5.Spectral.CuspDominated
