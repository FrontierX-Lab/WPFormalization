import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.Orbital
import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.Reduction

/-! Conditional OWN finite-Q reduction to actual critical spectral L1.
The finite-Q estimate is explicit and is not a normal geometry field or
classical assumption. The full orbital L1 supplier is already proved. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Topology
universe u v w z
namespace WP.V5.Spectral.CuspDominated
open WP WP.External WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.V5.Local.Joint
open CriticalCountProof CriticalMeanProof SharpFirstMoment PositiveDensityLimit
open WP.V5.Task2.CriticalMoving
open MeasureTheory Set Filter Polynomial Real
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : ClassicalBorderedWPSource W A.bordered)
  (Top : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H Top)
  (AC : AmbientCurveCompatibility A.ambient Top)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
include B W D Top MI AC

/-- The Cauchy constants are the ORIGINAL Ω applied to actual convolution
polynomials, not arbitrary approximants supplied through an interface.
All endpoints of [0,a] are retained, including psi(a) nonzero. -/
theorem actual_smooth_spectral_Cauchy_from_finite_Q
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hdensity : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (b : HuangBump) (psi : ℝ → ℝ) (hpsi : ExceptionalTest psi)
    (hFinite : FiniteQReduction A S b psi) :
    ∃ d : HuangPolynomialData G H A b,
      let value := fun Q : ℕ => WP.V5.Stage1.OrbitalEndpoint.criticalOrbitalFunctional A.bordered
        (huangPolynomialTest b (Polynomial.X*shiftedChebyshevTruncation (huangMultiplierA b)
          (testQuotient psi) (Q+1))) (((Q+1 : ℕ) : ℝ)*d.length)
      CauchySeq value ∧ ∃ m : ℝ, Tendsto value atTop (𝓝 m) ∧
        (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
          exceptionalStatistic S b X psi / (ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
        Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
          |exceptionalStatistic S b X psi / (ns i : ℝ)-m|
          ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  obtain ⟨M,hM,hbase⟩ := base_absolute_moment_on_cusp_scale A B W D Top MI AC gs ns hg hdensity b d
  obtain ⟨C,c,hC,hc,hfinite⟩ := hFinite d M hM
  have hquot := testQuotient_exceptional psi hpsi
  let a := huangMultiplierA b
  have ha : 0<a := by dsimp only [a]; linarith [bump_multiplier_gt_one b]
  let xi := testQuotient psi
  let delta : ℕ → ℝ := fun Q => SmoothCertificate.error a xi 0 Q
  have hdel : ∀ Q,0≤delta Q := SmoothCertificate.error_nonneg a ha.le xi hquot.1 0
  have hrapid := SmoothCertificate.error_rapid a ha xi hquot.1 4
  have hquad := quadratic_rapid_error_tendsto delta hdel hrapid
  have hq : Tendsto (fun Q : ℕ => Q+1) atTop atTop := tendsto_add_atTop_nat 1
  have hqr : Tendsto (fun Q : ℕ => ((Q+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hq
  have hexp : Tendsto (fun Q : ℕ => exp (-c*((Q+1 : ℕ) : ℝ))) atTop (𝓝 0) :=
    by simpa only [Function.comp_def,neg_mul] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hqr.const_mul_atTop hc))
  let error : ℕ → ℝ := fun Q => C*((1+(((Q+1 : ℕ) : ℝ)^2))*delta (Q+1)+exp (-c*((Q+1 : ℕ) : ℝ)))
  have herr : Tendsto error atTop (𝓝 0) := by
    simpa only [error,Function.comp_def,add_zero,mul_zero] using ((hquad.comp hq).add
        hexp).const_mul C
  let value := fun Q : ℕ => WP.V5.Stage1.OrbitalEndpoint.criticalOrbitalFunctional A.bordered
    (huangPolynomialTest b (Polynomial.X*shiftedChebyshevTruncation a xi (Q+1)))
    (((Q+1 : ℕ) : ℝ)*d.length)
  let Z := fun (i : ℕ) (X : G.Moduli (gs i) (ns i) (fun _ => 0)) =>
    exceptionalStatistic S b X psi / (ns i : ℝ)
  have hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G (gs i) (ns i)) := by
    filter_upwards [eventual_cusp_domain gs ns hg hdensity] with i hi
    exact positive_cusps_probability G (gs i) (ns i) (by unfold WP.Stable;omega) hi.2.1
  have happ : ∀ Q : ℕ, ∀ eta : ℝ, 0<eta → ∀ᶠ i in atTop,
      Integrable (Z i) (wpProbability G (gs i) (ns i)) ∧
      (∫ X,|Z i X-value Q| ∂wpProbability G (gs i) (ns i))≤error Q+eta := by
    intro Q
    let p := shiftedChebyshevTruncation a xi (Q+1)
    have hdeg : (Polynomial.X * p).natDegree≤Q+1 := SmoothCertificate.times_X_natDegree a xi (Q+1)
        (by omega)
    have ht := polynomial_test_admissible b d.length d.bound (by linarith [d.length_ge_one])
      d.bound_nonneg d.convolution_tests (Polynomial.X*p) (Q+1) hdeg
    have htest := (actual_cusp_orbital_L1 A B W D Top MI AC gs ns hg hdensity
      (huangPolynomialTest b (Polynomial.X*p)) (((Q+1 : ℕ) : ℝ)*d.length) _ ht
      (actual_polynomial_test_smooth b _)).2
    let Y := fun (i : ℕ) (X : G.Moduli (gs i) (ns i) (fun _ => 0)) =>
      huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p))
        (((Q+1 : ℕ) : ℝ)*d.length) / (ns i : ℝ)
    have hrem : Tendsto (fun i => C / (ns i : ℝ)) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp
        (WP.V5.DenseSimple.cusps_tendsto gs ns hg hdensity)).const_div_atTop C
    apply eventual_constant_approximation (fun i => wpProbability G (gs i) (ns i)) Z Y
      (value Q) (error Q) (fun i => C / (ns i : ℝ)) hrem htest ?_ hprob
    filter_upwards [eventual_cusp_domain gs ns hg hdensity,hbase] with i hi hbi
    have hf := hfinite (gs i) (ns i) (Q+1) hi.1 hi.2.1 (by omega) hi.2.2 hbi p
      (delta (Q+1)) (hdel _) hdeg (SmoothCertificate.error_sup a xi hquot.1 (Q+1))
    rw [testQuotient_cancel psi hpsi] at hf
    refine ⟨hf.1.div_const _,hf.2.1.div_const _,?_⟩
    have heq : C*((1+(((Q+1 : ℕ) : ℝ)^2))*delta (Q+1)+exp (-c*((Q+1 : ℕ) : ℝ))+1 / (ns i : ℝ))=
        error Q+C / (ns i : ℝ) := by dsimp only [error];ring
    rw [heq] at hf
    exact hf.2.2
  refine ⟨d,?_⟩
  exact constants_cauchy_and_L1_limit (fun i => wpProbability G (gs i) (ns i)) Z hprob value
      error herr happ


end WP.V5.Spectral.CuspDominated
