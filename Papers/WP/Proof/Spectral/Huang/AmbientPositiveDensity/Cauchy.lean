import Papers.WP.Proof.Spectral.Huang.AmbientPositiveDensity.FiniteQ
import Papers.WP.Proof.Spectral.Huang.PositiveDensityLimit.SourceLimit
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.Full

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Spectral.AmbientPositive
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open CriticalCountProof CriticalMeanProof DetectorProof
open WP.V5.Task2.CriticalMoving PositiveDensityLimit PositiveDensityTransfer SharpFirstMoment
open Filter MeasureTheory Polynomial Real Set
open scoped _root_.Topology
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}
 (Top:MulticurveTopology.{u,v,w,z} G H)(A:AmbientRealization H)
 (AC:AmbientCurveCompatibility A Top)(B:SourceBundle A AC.complete_domain)(W:ClassicalWPSource B)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(D:ClassicalBorderedWPSource W M)
 (MI:MirzakhaniIntegration G H Top)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
include Top A AC B W M D MI

lemma positive_base_absolute_moment (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam))
    (b:HuangBump)(L testBound:ℝ)
    (hTest:∀j:ℕ,1 ≤ j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ i in atTop,
      Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>huangPrimitiveOrbital H X (huangConvolutionTest b 1) L) (wpProbability G (gs i) (ns i)) ∧
      (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        |huangPrimitiveOrbital H X (huangConvolutionTest b 1) L|
          ∂wpProbability G (gs i) (ns i))≤C*(gs i : ℝ) := by
  let m := WP.V5.Stage1.PositiveFunctional.orbitalFunctional M lam
    (huangConvolutionTest b 1) L
  have ht : HuangTest (huangConvolutionTest b 1) L testBound := by
    simpa only [Nat.cast_one, one_mul] using hTest 1 le_rfl
  have hh := WP.V5.NonsimpleL2.original_full_orbital_l1 H Top MI A AC B W D.slices M D.native
    gs ns hg lam hlam hdensity _ L testBound ht
    (ShiftedFourier.actual_convolution_test_smooth_compact b 1 le_rfl).2
  refine ⟨|m|+1,by positivity,?_⟩
  have he := (tendsto_order.mp hh.2).2 1 zero_lt_one
  filter_upwards [eventual_positive_density_domain gs ns hg lam hlam hdensity,he,hh.1] with i hi hei hn
  let : IsProbabilityMeasure (wpProbability G (gs i) (ns i)) :=
    positive_cusps_probability G (gs i) (ns i) (by unfold WP.Stable;omega) hi.2.1
  have hgp : 0<(gs i : ℝ) := by exact_mod_cast (show 0<gs i by omega)
  have hm : Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      |huangPrimitiveOrbital H X (huangConvolutionTest b 1) L/(gs i : ℝ)-m|)
      (wpProbability G (gs i) (ns i)) := (hn.sub (integrable_const m)).abs
  have hb : (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |huangPrimitiveOrbital H X (huangConvolutionTest b 1) L/(gs i : ℝ)|
      ∂wpProbability G (gs i) (ns i))≤1+|m| := by
    calc
      _ ≤ ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
          |huangPrimitiveOrbital H X (huangConvolutionTest b 1) L/(gs i : ℝ)-m|+|m|
          ∂wpProbability G (gs i) (ns i) := by
        apply integral_mono hn.abs (hm.add (integrable_const _))
        intro X
        simpa only [Pi.add_apply, Pi.abs_apply, Pi.div_apply, sub_zero] using
          abs_sub_le (huangPrimitiveOrbital H X (huangConvolutionTest b 1) L/(gs i : ℝ)) m 0
      _ = (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
          |huangPrimitiveOrbital H X (huangConvolutionTest b 1) L/(gs i : ℝ)-m|
          ∂wpProbability G (gs i) (ns i))+|m| := by
        rw [integral_add hm (integrable_const _)]
        simp only [integral_const,probReal_univ,one_smul]
      _ ≤ _ := by dsimp only [m] at *; linarith
  simp only [abs_div,abs_of_pos hgp,integral_div] at hb
  refine ⟨(hn.mul_const (gs i:ℝ)).congr (Eventually.of_forall (fun X=>by
    dsimp only
    field_simp)),?_⟩
  exact (div_le_iff₀ hgp).mp (by linarith :
    (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |huangPrimitiveOrbital H X (huangConvolutionTest b 1) L|
      ∂wpProbability G (gs i) (ns i))/(gs i : ℝ)≤|m|+1)


include S RH

theorem positive_smooth_spectral_Cauchy
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam))
    (b : HuangBump) (psi : ℝ → ℝ) (hpsi : ExceptionalTest psi)
    (L testBound:ℝ)(hL:1 ≤ L)(hTestBound:0 ≤ testBound)
    (hTest:∀j:ℕ,1 ≤ j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound) :
      let value := fun Q : ℕ => WP.V5.Stage1.PositiveFunctional.orbitalFunctional M lam
        (huangPolynomialTest b (Polynomial.X*shiftedChebyshevTruncation (huangMultiplierA b)
          (testQuotient psi) (Q+1))) (((Q+1 : ℕ) : ℝ)*L)
      CauchySeq value ∧ ∃ m : ℝ, Tendsto value atTop (𝓝 m) ∧
        (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
          exceptionalStatistic S b X psi/(gs i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
        Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
          |exceptionalStatistic S b X psi/(gs i : ℝ)-m|
          ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨M0,hM0,hbase⟩ := positive_base_absolute_moment Top A AC B W M D MI gs ns hg lam hlam hdensity b L testBound hTest
  obtain ⟨C,c,hC,hc,hfinite⟩ := positive_finite_Q_L1_transfer G H A B W S RH b L testBound hL hTestBound hTest
    (testQuotient psi) (testQuotient_exceptional psi hpsi) (lam+1) M0 (by linarith) hM0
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
    simpa only [error,Function.comp_def,add_zero,mul_zero] using ((hquad.comp hq).add hexp).const_mul C
  let value := fun Q : ℕ => WP.V5.Stage1.PositiveFunctional.orbitalFunctional M lam
    (huangPolynomialTest b (Polynomial.X*shiftedChebyshevTruncation a xi (Q+1)))
    (((Q+1 : ℕ) : ℝ)*L)
  let Z := fun (i : ℕ) (X : G.Moduli (gs i) (ns i) (fun _ => 0)) =>
    exceptionalStatistic S b X psi/(gs i : ℝ)
  have hprob := eventual_actual_wp_probability G gs ns hg lam hlam hdensity
  have happ : ∀ Q : ℕ, ∀ eta : ℝ, 0<eta → ∀ᶠ i in atTop,
      Integrable (Z i) (wpProbability G (gs i) (ns i)) ∧
      (∫ X,|Z i X-value Q| ∂wpProbability G (gs i) (ns i))≤error Q+eta := by
    intro Q
    let p := shiftedChebyshevTruncation a xi (Q+1)
    have hdeg : (Polynomial.X*p).natDegree≤Q+1 := SmoothCertificate.times_X_natDegree a xi (Q+1) (by omega)
    have ht := polynomial_test_admissible b L testBound (by linarith [hL])
      hTestBound hTest (Polynomial.X*p) (Q+1) hdeg
    have hwhole:=WP.V5.NonsimpleL2.original_full_orbital_l1 H Top MI A AC B W D.slices M D.native
      gs ns hg lam hlam hdensity (huangPolynomialTest b (Polynomial.X*p)) (((Q+1:ℕ):ℝ)*L) _ ht
      (actual_polynomial_test_smooth b _)
    have htest:=hwhole.2
    let Y := fun (i : ℕ) (X : G.Moduli (gs i) (ns i) (fun _ => 0)) =>
      huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p))
        (((Q+1 : ℕ) : ℝ)*L)/(gs i : ℝ)
    have hrem : Tendsto (fun i => C/(gs i : ℝ)) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp hg).const_div_atTop C
    apply eventual_constant_approximation (fun i => wpProbability G (gs i) (ns i)) Z Y
      (value Q) (error Q) (fun i => C/(gs i : ℝ)) hrem htest ?_ hprob
    have hnInf:=WP.V5.Stage1.LeadingLimit.cusps_tendsto_of_positive_density gs ns hg lam hlam hdensity
    filter_upwards [eventual_positive_density_domain gs ns hg lam hlam hdensity,hbase,hwhole.1,hnInf.eventually_ge_atTop 3] with i hi hbi hpi hn3
    have hf := hfinite (gs i) (ns i) (Q+1) hi.1 hn3 (by omega) hi.2.2 hbi.1 hbi.2 p
      (delta (Q+1)) (hdel _) hdeg (SmoothCertificate.error_sup a xi hquot.1 (Q+1))
        ((hpi.mul_const (gs i:ℝ)).congr (Eventually.of_forall (fun X=>by
          dsimp only
          field_simp [show (gs i:ℝ) ≠ 0 from by exact_mod_cast (show gs i ≠ 0 by omega)])))
    rw [testQuotient_cancel psi hpsi] at hf
    refine ⟨hf.1.div_const _,hf.2.1.div_const _,?_⟩
    have heq : C*((1+(((Q+1 : ℕ) : ℝ)^2))*delta (Q+1)+exp (-c*((Q+1 : ℕ) : ℝ))+1/(gs i : ℝ))=
        error Q+C/(gs i : ℝ) := by dsimp only [error];ring
    rw [heq] at hf
    exact hf.2.2
  exact constants_cauchy_and_L1_limit (fun i => wpProbability G (gs i) (ns i)) Z hprob value error herr happ


end WP.V5.Spectral.AmbientPositive
