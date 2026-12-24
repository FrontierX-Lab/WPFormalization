import Papers.WP.Proof.Spectral.Huang.AmbientPhysical.Weighted

/-! Scalar-normalizer transfer for actual continuous spectral tests.
The source moduli g,n are unchanged; only the displayed positive scale varies.
The unnormalized actual weighted approximation and pure smooth Cc approximation
are reused from their sole owners. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.AmbientPhysical
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.AmbientSpectral CriticalCountProof CriticalMeanProof PositiveDensityLimit PositiveDensityRadon
open PhysicalEnergy MeasureTheory Set Filter Real
open scoped _root_.Topology CompactlySupported
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)
include RH

lemma scaled_spectral_weighted_approximation_bound (b : HuangBump) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (a : ℝ) (ha : 0 ≤ a) (chi : SmoothRayTest) (F phi : ℝ → ℝ)
        (eps : ℝ)
    (hprod : ∀ x : ℝ,chi x*F x=F x)
    (herror : ∀ x : ℝ,|phi x-F x|≤ eps*chi x) :
    |exceptionalStatistic S b X F/a-exceptionalStatistic S b X phi/a|≤
      eps*(exceptionalStatistic S b X chi/a) := by
  rw [←sub_div,abs_div,abs_of_nonneg (ha),abs_sub_comm]
  exact (div_le_div_of_nonneg_right (spectral_weighted_approximation_bound A S RH b X chi F phi
      eps hprod herror)
    ha).trans_eq (mul_div_assoc _ _ _)

lemma scaled_continuous_statistic_integrable_of_approximation (b : HuangBump) (g n : ℕ) (a : ℝ)
    (ha : 0 ≤ a)
    (chi : SmoothRayTest) (F phi : ℝ → ℝ) (hF : Measurable F)
    (hprod : ∀ x : ℝ,chi x*F x=F x)
    (herror : ∀ x : ℝ,|phi x-F x|≤1*chi x)
    (hiPhi : Integrable (fun X : G.Moduli g n (fun _ => 0) => exceptionalStatistic S b X phi/a)
      (wpProbability G g n))
    (hiChi : Integrable (fun X : G.Moduli g n (fun _ => 0) => exceptionalStatistic S b X chi/a)
      (wpProbability G g n)) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) => exceptionalStatistic S b X F/a)
      (wpProbability G g n) := by
  apply (hiPhi.abs.add hiChi.abs).mono'
    ((actual_exceptional_statistic_measurable S b g n F hF).div_const a).aestronglyMeasurable
  apply ae_of_all
  intro X
  change |exceptionalStatistic S b X F/a|≤
    |exceptionalStatistic S b X phi/a|+|exceptionalStatistic S b X chi/a|
  have h := scaled_spectral_weighted_approximation_bound A S RH b X a ha chi F phi 1 hprod herror
  rw [one_mul] at h
  have ht := abs_sub_le (exceptionalStatistic S b X F/a)
    (exceptionalStatistic S b X phi/a) 0
  simp only [sub_zero] at ht
  linarith [le_abs_self (exceptionalStatistic S b X chi/a)]

lemma scaled_continuous_ray_L1_of_actual_smooth_L1
    (b : HuangBump) (gs ns : ℕ → ℕ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (mu : Measure AboveOne)
        [IsLocallyFiniteMeasure mu]
    (hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G (gs i) (ns i)))
    (hSmooth : ∀ phi : SmoothRayTest,
      (∀ᶠ i in atTop,Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        exceptionalStatistic S b X phi/(a i)) (wpProbability G (gs i) (ns i))) ∧
      Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        |exceptionalStatistic S b X phi/(a i)-(∫ x : AboveOne,phi x ∂mu)|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0))
    (f : CompactlySupportedContinuousMap AboveOne ℝ) :
    (∀ᶠ i in atTop,Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      exceptionalStatistic S b X (rayZeroExtend f)/(a i)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |exceptionalStatistic S b X (rayZeroExtend f)/(a i)-(∫ x : AboveOne,f x ∂mu)|
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨chi,hchi,hprod,hApprox⟩ := continuous_ray_test_smooth_weighted_approximation f
  let epsQ : ℕ → ℝ := fun Q => 1/((Q+1 : ℕ) : ℝ)
  have hepsQ : ∀ Q : ℕ,0< epsQ Q := fun Q => by dsimp only [epsQ];positivity
  choose phi hphi using (fun Q : ℕ => hApprox (epsQ Q) (hepsQ Q))
  let mchi : ℝ := ∫ x : AboveOne,chi x ∂mu
  have hmchi : 0≤ mchi := integral_nonneg (fun x : AboveOne => (hchi x).1)
  let Z := fun (i : ℕ) (X : G.Moduli (gs i) (ns i) (fun _ => 0)) =>
    exceptionalStatistic S b X (rayZeroExtend f)/(a i)
  let Y := fun (Q i : ℕ) (X : G.Moduli (gs i) (ns i) (fun _ => 0)) =>
    exceptionalStatistic S b X (phi Q)/(a i)
  let Zchi := fun (i : ℕ) (X : G.Moduli (gs i) (ns i) (fun _ => 0)) =>
    exceptionalStatistic S b X chi/(a i)
  have hchiMean : Tendsto (fun i => ∫ X,Zchi i X ∂wpProbability G (gs i) (ns i)) atTop (𝓝 mchi) :=
    expectation_tendsto_of_L1 _ Zchi hprob (hSmooth chi).1 mchi (hSmooth chi).2
  have hchiBound : ∀ᶠ i in atTop,(∫ X,Zchi i X ∂wpProbability G (gs i) (ns i))≤ mchi+1 :=
    ((tendsto_order.mp hchiMean).2 (mchi+1) (by linarith)).mono (fun _ h => h.le)
  have hInt : ∀ᶠ i in atTop,Integrable (Z i) (wpProbability G (gs i) (ns i)) := by
    filter_upwards [(hSmooth (phi 0)).1,(hSmooth chi).1] with i hiPhi hiChi
    exact scaled_continuous_statistic_integrable_of_approximation A S RH b (gs i) (ns i) (a i)
        (ha i) chi
      (rayZeroExtend f) (phi 0) (rayZeroExtend_smooth_domain_properties f).1.measurable hprod
      (by simpa only [epsQ,Nat.zero_add,Nat.cast_one,div_one] using hphi 0) hiPhi hiChi
  let value : ℕ → ℝ := fun Q => ∫ x : AboveOne,phi Q x ∂mu
  let error : ℕ → ℝ := fun Q => epsQ Q*(mchi+1)
  have hepsLim : Tendsto epsQ atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
  have herr : Tendsto error atTop (𝓝 0) := by
    simpa only [error,zero_mul] using hepsLim.mul_const (mchi+1)
  have hvalue : Tendsto value atTop (𝓝 (∫ x : AboveOne,f x ∂mu)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
      (by simpa only [zero_mul] using hepsLim.mul_const mchi)
    apply Eventually.of_forall
    intro Q
    simpa only [Real.norm_eq_abs] using continuous_measure_weighted_approximation mu f chi (phi
        Q) (epsQ Q) (hphi Q)
  have happ : ∀ Q : ℕ,∀ eta : ℝ,0< eta → ∀ᶠ i in atTop,
      Integrable (Z i) (wpProbability G (gs i) (ns i)) ∧
      (∫ X,|Z i X-value Q| ∂wpProbability G (gs i) (ns i))≤ error Q+eta := by
    intro Q
    apply eventual_constant_approximation (fun i => wpProbability G (gs i) (ns i)) Z (Y Q)
      (value Q) (error Q) (fun _ : ℕ => 0) tendsto_const_nhds (hSmooth (phi Q)).2 ?_ hprob
    filter_upwards [hInt,(hSmooth (phi Q)).1,(hSmooth chi).1,hchiBound] with i hi hiPhi hiChi
        hiBound
    refine ⟨hi,hiPhi,?_⟩
    have hd : (∫ X,|Z i X-Y Q i X| ∂wpProbability G (gs i) (ns i))≤
        epsQ Q*(∫ X,Zchi i X ∂wpProbability G (gs i) (ns i)) := by
      calc
        _ ≤ ∫ X,epsQ Q*Zchi i X ∂wpProbability G (gs i) (ns i) := by
          apply integral_mono (hi.sub hiPhi).abs (hiChi.const_mul (epsQ Q))
          intro X
          exact scaled_spectral_weighted_approximation_bound A S RH b X (a i) (ha i) chi
              (rayZeroExtend f) (phi Q)
            (epsQ Q) hprod (hphi Q)
        _ = _ := integral_const_mul _ _
    have hb := mul_le_mul_of_nonneg_left hiBound (hepsQ Q).le
    dsimp only [error]
    linarith
  obtain ⟨_hc,m,hVm,_hi,hL1⟩ := constants_cauchy_and_L1_limit
    (fun i => wpProbability G (gs i) (ns i)) Z hprob value error herr happ
  have hm : m=(∫ x : AboveOne,f x ∂mu) := tendsto_nhds_unique hVm hvalue
  rw [hm] at hL1
  exact ⟨hInt,hL1⟩


end WP.V5.AmbientPhysical
