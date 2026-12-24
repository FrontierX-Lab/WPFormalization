import Papers.WP.Proof.Spectral.Huang.AmbientFiniteQ.Source
import Papers.WP.Proof.Spectral.Huang.AllGenusCuspCompletion.Orbital
import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.SourceLimit

/-! ACTIVE conditional OWN all-genus smooth spectral limit. The sole pending
premise is the explicitly displayed SIMPLE random-L1 supplier. No new prior. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Topology
universe u v w z
namespace WP.V5.AmbientPhysical
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.V5.Local.Joint
open CriticalCountProof CriticalMeanProof SharpFirstMoment PositiveDensityLimit
open WP.V5.Task2.CriticalMoving
open MeasureTheory Set Filter Polynomial Real
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H) {hc:CompleteAmbient A}
 (B:SourceBundle A hc)(W:ClassicalWPSource B)
 (M:HuangBorderedModuliFamily.{u,v,w} G) (D:ClassicalBorderedWPSource W M)
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (AC:AmbientCurveCompatibility A Top)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
include B W D Top MI AC RH
theorem actual_smooth_spectral_Cauchy
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (hr : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 0))
    (b : HuangBump) (psi : ℝ → ℝ) (hpsi : ExceptionalTest psi)
    (L testBound:ℝ)(hL:1 ≤ L)(hTestBound:0 ≤ testBound)
    (hTest:∀j:ℕ,1 ≤ j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound) :
      let value := fun Q : ℕ => WP.V5.Stage1.OrbitalEndpoint.criticalOrbitalFunctional M
        (huangPolynomialTest b (Polynomial.X*shiftedChebyshevTruncation (huangMultiplierA b)
          (testQuotient psi) (Q+1))) (((Q+1 : ℕ) : ℝ)*L)
      CauchySeq value ∧ ∃ m : ℝ, Tendsto value atTop (𝓝 m) ∧
        (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
          exceptionalStatistic S b X psi / (ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
        Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
          |exceptionalStatistic S b X psi / (ns i : ℝ)-m|
          ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨C,c,hC,hc,hfinite⟩:=WP.V5.AmbientFiniteQ.actual_cusp_finite_Q_transfer_arbitrary_genera
    A B W D.slices M D.native Top MI AC S RH gs ns hn hr b L testBound
    hL hTestBound hTest (testQuotient psi) (testQuotient_exceptional psi hpsi)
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
  let value := fun Q : ℕ => WP.V5.Stage1.OrbitalEndpoint.criticalOrbitalFunctional M
    (huangPolynomialTest b (Polynomial.X*shiftedChebyshevTruncation a xi (Q+1)))
    (((Q+1 : ℕ) : ℝ)*L)
  let Z := fun (i : ℕ) (X : G.Moduli (gs i) (ns i) (fun _ => 0)) =>
    exceptionalStatistic S b X psi / (ns i : ℝ)
  have hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G (gs i) (ns i)) := by
    filter_upwards [hn.eventually_ge_atTop 3] with i hi
    exact positive_cusps_probability G (gs i) (ns i) (by unfold WP.Stable;omega) (by omega)
  have happ : ∀ Q : ℕ, ∀ eta : ℝ, 0<eta → ∀ᶠ i in atTop,
      Integrable (Z i) (wpProbability G (gs i) (ns i)) ∧
      (∫ X,|Z i X-value Q| ∂wpProbability G (gs i) (ns i))≤error Q+eta := by
    intro Q
    let p := shiftedChebyshevTruncation a xi (Q+1)
    have hdeg : (Polynomial.X * p).natDegree≤Q+1 := SmoothCertificate.times_X_natDegree a xi (Q+1)
        (by omega)
    have ht := polynomial_test_admissible b L testBound (by linarith [hL])
      hTestBound hTest (Polynomial.X*p) (Q+1) hdeg
    have htest := (WP.V5.CuspComplete.original_full_orbital_cusp_dominated_l1
      H Top MI A AC B W D.slices M D.native gs ns hn hr
      (huangPolynomialTest b (Polynomial.X*p)) (((Q+1 : ℕ) : ℝ)*L) _ ht).2
    let Y := fun (i : ℕ) (X : G.Moduli (gs i) (ns i) (fun _ => 0)) =>
      huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p))
        (((Q+1 : ℕ) : ℝ)*L) / (ns i : ℝ)
    have hrem : Tendsto (fun i => C / (ns i : ℝ)) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp
        hn).const_div_atTop C
    apply eventual_constant_approximation (fun i => wpProbability G (gs i) (ns i)) Z Y
      (value Q) (error Q) (fun i => C / (ns i : ℝ)) hrem htest ?_ hprob
    have hf:=hfinite (Q+1) (by omega) p (delta (Q+1)) (hdel _) hdeg
      (SmoothCertificate.error_sup a xi hquot.1 (Q+1))
    rw [testQuotient_cancel psi hpsi] at hf
    filter_upwards [hf] with i hi
    refine ⟨hi.1,hi.2.1,?_⟩
    have heq:C*((1+(((Q+1:ℕ):ℝ)^2))*delta (Q+1)+exp (-c*((Q+1:ℕ):ℝ))+1/(ns i:ℝ))=
      error Q+C/(ns i:ℝ):=by dsimp only [error];ring
    rw [heq] at hi
    exact hi.2.2
  exact constants_cauchy_and_L1_limit (fun i => wpProbability G (gs i) (ns i)) Z hprob value
      error herr happ

end WP.V5.AmbientPhysical
