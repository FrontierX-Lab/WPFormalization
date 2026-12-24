import Papers.WP.Proof.Spectral.Huang.PhysicalEnergy.Support
import Papers.WP.Proof.Spectral.Huang.PhysicalEnergy.Measurability
import Papers.WP.Proof.Spectral.Huang.PhysicalEnergy.SmoothApprox

/-! True continuous compact-test transfer. Every approximation error is
controlled by ONE actual nonnegative smooth spectral statistic. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PhysicalEnergy
open WP.External CriticalCountProof CriticalMeanProof PositiveDensityLimit PositiveDensityRadon
open MeasureTheory Set Filter Real
open scoped _root_.Topology CompactlySupported

lemma smooth_cutoff_finite_window (b : HuangBump) (chi : SmoothRayTest) :
    ∃ t : ℝ,t<1/4 ∧ ∀ E : ℝ,0< E → E<1/4 → t< E → chi (exceptionalMultiplier b E)=0 := by
  have hc : ExceptionalTest chi := ⟨chi.contDiff,chi.hasCompactSupport,chi.tsupport_subset⟩
  obtain ⟨eps,_F,_heps,heps4,_hF,_hb,hw⟩ := MultiplierWindow.multiplier_test_window_proved b
    (testQuotient chi) (testQuotient_exceptional chi hc)
  refine ⟨1/4-eps,by linarith,?_⟩
  intro E hp hq he
  have hz := (hw E hp hq).2 he
  have hcancel := congrFun (testQuotient_cancel chi hc) (exceptionalMultiplier b E)
  exact hcancel.symm.trans hz

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : HuangCarrierGeometry G H}
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
include RH

lemma spectral_weighted_approximation_bound (b : HuangBump) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (chi : SmoothRayTest) (F phi : ℝ → ℝ) (eps : ℝ)
    (hprod : ∀ x : ℝ,chi x*F x=F x)
    (herror : ∀ x : ℝ,|phi x-F x|≤ eps*chi x) :
    |exceptionalStatistic S b X phi-exceptionalStatistic S b X F|≤ eps*exceptionalStatistic S b X chi := by
  obtain ⟨t,ht,hchi⟩ := smooth_cutoff_finite_window b chi
  have hF : ∀ E : ℝ,0< E → E<1/4 → t< E → F (exceptionalMultiplier b E)=0 := by
    intro E hp hq he
    have h := hprod (exceptionalMultiplier b E)
    rw [hchi E hp hq he,zero_mul] at h
    exact h.symm
  have hphi : ∀ E : ℝ,0< E → E<1/4 → t< E → phi (exceptionalMultiplier b E)=0 := by
    intro E hp hq he
    have h := herror (exceptionalMultiplier b E)
    rw [hF E hp hq he,hchi E hp hq he,sub_zero,mul_zero] at h
    exact abs_nonpos_iff.mp h
  rw [exceptionalStatistic_eq_finite_sum S RH b X phi t ht hphi,
    exceptionalStatistic_eq_finite_sum S RH b X F t ht hF,
    exceptionalStatistic_eq_finite_sum S RH b X chi t ht hchi,
    ←Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _hj
  unfold exceptionalTerm
  cases he : S.positiveEigenvalue X j with
  | none => simpa only [sub_self,abs_zero,mul_zero] using (le_refl (0 : ℝ))
  | some E =>
      change |(if 0< E ∧ E<1/4 then phi (exceptionalMultiplier b E) else 0)-
        (if 0< E ∧ E<1/4 then F (exceptionalMultiplier b E) else 0)|≤
        eps*(if 0< E ∧ E<1/4 then chi (exceptionalMultiplier b E) else 0)
      split_ifs
      · exact herror _
      · simpa only [sub_self,abs_zero,mul_zero] using (le_refl (0 : ℝ))

lemma normalized_spectral_weighted_approximation_bound (b : HuangBump) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (chi : SmoothRayTest) (F phi : ℝ → ℝ) (eps : ℝ)
    (hprod : ∀ x : ℝ,chi x*F x=F x)
    (herror : ∀ x : ℝ,|phi x-F x|≤ eps*chi x) :
    |exceptionalStatistic S b X F/(g : ℝ)-exceptionalStatistic S b X phi/(g : ℝ)|≤
      eps*(exceptionalStatistic S b X chi/(g : ℝ)) := by
  rw [←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg g : (0 : ℝ)≤(g : ℝ)),abs_sub_comm]
  exact (div_le_div_of_nonneg_right (spectral_weighted_approximation_bound S RH b X chi F phi eps hprod herror)
    (Nat.cast_nonneg _)).trans_eq (mul_div_assoc _ _ _)

lemma continuous_statistic_integrable_of_approximation (b : HuangBump) (g n : ℕ)
    (chi : SmoothRayTest) (F phi : ℝ → ℝ) (hF : Measurable F)
    (hprod : ∀ x : ℝ,chi x*F x=F x)
    (herror : ∀ x : ℝ,|phi x-F x|≤1*chi x)
    (hiPhi : Integrable (fun X : G.Moduli g n (fun _ => 0) => exceptionalStatistic S b X phi/(g : ℝ))
      (wpProbability G g n))
    (hiChi : Integrable (fun X : G.Moduli g n (fun _ => 0) => exceptionalStatistic S b X chi/(g : ℝ))
      (wpProbability G g n)) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) => exceptionalStatistic S b X F/(g : ℝ))
      (wpProbability G g n) := by
  apply (hiPhi.abs.add hiChi.abs).mono'
    ((actual_exceptional_statistic_measurable S b g n F hF).div_const (g : ℝ)).aestronglyMeasurable
  apply ae_of_all
  intro X
  change |exceptionalStatistic S b X F/(g : ℝ)|≤
    |exceptionalStatistic S b X phi/(g : ℝ)|+|exceptionalStatistic S b X chi/(g : ℝ)|
  have h := normalized_spectral_weighted_approximation_bound S RH b X chi F phi 1 hprod herror
  rw [one_mul] at h
  have ht := abs_sub_le (exceptionalStatistic S b X F/(g : ℝ))
    (exceptionalStatistic S b X phi/(g : ℝ)) 0
  simp only [sub_zero] at ht
  linarith [le_abs_self (exceptionalStatistic S b X chi/(g : ℝ))]

omit RH in
lemma continuous_measure_weighted_approximation (mu : Measure AboveOne) [IsLocallyFiniteMeasure mu]
    (f : CompactlySupportedContinuousMap AboveOne ℝ) (chi phi : SmoothRayTest) (eps : ℝ)
    (herror : ∀ x : ℝ,|phi x-rayZeroExtend f x|≤ eps*chi x) :
    |(∫ x : AboveOne,phi x ∂mu)-(∫ x : AboveOne,f x ∂mu)|≤ eps*(∫ x : AboveOne,chi x ∂mu) := by
  have hiPhi : Integrable (fun x : AboveOne => phi x) mu :=
    (smoothRestriction phi).continuous.integrable_of_hasCompactSupport (smoothRestriction phi).hasCompactSupport
  have hiChi : Integrable (fun x : AboveOne => chi x) mu :=
    (smoothRestriction chi).continuous.integrable_of_hasCompactSupport (smoothRestriction chi).hasCompactSupport
  have hif : Integrable f mu := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hiDiff : Integrable (fun x : AboveOne => phi x-f x) mu := hiPhi.sub hif
  rw [←integral_sub hiPhi hif]
  calc
    _ ≤ ∫ x : AboveOne,|phi x-f x| ∂mu := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x : AboveOne => phi x-f x)
    _ ≤ ∫ x : AboveOne,eps*chi x ∂mu := by
      apply integral_mono hiDiff.abs (hiChi.const_mul eps)
      intro x
      change |phi x-f x|≤ eps*chi x
      simpa only [rayZeroExtend_apply] using herror x
    _ = _ := integral_const_mul _ _

/-- The actual continuous test is obtained by one common compact smooth
majorant and actual smooth L1 limits. This internal transfer is consumed
below by the constructed Radon measure, not used as a new source field. -/
lemma continuous_ray_L1_of_actual_smooth_L1
    (b : HuangBump) (gs ns : ℕ → ℕ) (mu : Measure AboveOne) [IsLocallyFiniteMeasure mu]
    (hprob : ∀ᶠ i in atTop,IsProbabilityMeasure (wpProbability G (gs i) (ns i)))
    (hSmooth : ∀ phi : SmoothRayTest,
      (∀ᶠ i in atTop,Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        exceptionalStatistic S b X phi/(gs i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
      Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        |exceptionalStatistic S b X phi/(gs i : ℝ)-(∫ x : AboveOne,phi x ∂mu)|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0))
    (f : CompactlySupportedContinuousMap AboveOne ℝ) :
    (∀ᶠ i in atTop,Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      exceptionalStatistic S b X (rayZeroExtend f)/(gs i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |exceptionalStatistic S b X (rayZeroExtend f)/(gs i : ℝ)-(∫ x : AboveOne,f x ∂mu)|
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨chi,hchi,hprod,hApprox⟩ := continuous_ray_test_smooth_weighted_approximation f
  let epsQ : ℕ → ℝ := fun Q => 1/((Q+1 : ℕ) : ℝ)
  have hepsQ : ∀ Q : ℕ,0< epsQ Q := fun Q => by dsimp only [epsQ];positivity
  choose phi hphi using (fun Q : ℕ => hApprox (epsQ Q) (hepsQ Q))
  let mchi : ℝ := ∫ x : AboveOne,chi x ∂mu
  have hmchi : 0≤ mchi := integral_nonneg (fun x : AboveOne => (hchi x).1)
  let Z := fun (i : ℕ) (X : G.Moduli (gs i) (ns i) (fun _ => 0)) =>
    exceptionalStatistic S b X (rayZeroExtend f)/(gs i : ℝ)
  let Y := fun (Q i : ℕ) (X : G.Moduli (gs i) (ns i) (fun _ => 0)) =>
    exceptionalStatistic S b X (phi Q)/(gs i : ℝ)
  let Zchi := fun (i : ℕ) (X : G.Moduli (gs i) (ns i) (fun _ => 0)) =>
    exceptionalStatistic S b X chi/(gs i : ℝ)
  have hchiMean : Tendsto (fun i => ∫ X,Zchi i X ∂wpProbability G (gs i) (ns i)) atTop (𝓝 mchi) :=
    expectation_tendsto_of_L1 _ Zchi hprob (hSmooth chi).1 mchi (hSmooth chi).2
  have hchiBound : ∀ᶠ i in atTop,(∫ X,Zchi i X ∂wpProbability G (gs i) (ns i))≤ mchi+1 :=
    ((tendsto_order.mp hchiMean).2 (mchi+1) (by linarith)).mono (fun _ h => h.le)
  have hInt : ∀ᶠ i in atTop,Integrable (Z i) (wpProbability G (gs i) (ns i)) := by
    filter_upwards [(hSmooth (phi 0)).1,(hSmooth chi).1] with i hiPhi hiChi
    exact continuous_statistic_integrable_of_approximation S RH b (gs i) (ns i) chi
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
    simpa only [Real.norm_eq_abs] using continuous_measure_weighted_approximation mu f chi (phi Q) (epsQ Q) (hphi Q)
  have happ : ∀ Q : ℕ,∀ eta : ℝ,0< eta → ∀ᶠ i in atTop,
      Integrable (Z i) (wpProbability G (gs i) (ns i)) ∧
      (∫ X,|Z i X-value Q| ∂wpProbability G (gs i) (ns i))≤ error Q+eta := by
    intro Q
    apply eventual_constant_approximation (fun i => wpProbability G (gs i) (ns i)) Z (Y Q)
      (value Q) (error Q) (fun _ : ℕ => 0) tendsto_const_nhds (hSmooth (phi Q)).2 ?_ hprob
    filter_upwards [hInt,(hSmooth (phi Q)).1,(hSmooth chi).1,hchiBound] with i hi hiPhi hiChi hiBound
    refine ⟨hi,hiPhi,?_⟩
    have hd : (∫ X,|Z i X-Y Q i X| ∂wpProbability G (gs i) (ns i))≤
        epsQ Q*(∫ X,Zchi i X ∂wpProbability G (gs i) (ns i)) := by
      calc
        _ ≤ ∫ X,epsQ Q*Zchi i X ∂wpProbability G (gs i) (ns i) := by
          apply integral_mono (hi.sub hiPhi).abs (hiChi.const_mul (epsQ Q))
          intro X
          exact normalized_spectral_weighted_approximation_bound S RH b X chi (rayZeroExtend f) (phi Q)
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

variable (G) (H) (A)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (W : WP.V5.Local.WPSource.ClassicalWPSource B)
  (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
include G H A S RH B W D

/-- ALL continuous compact multiplier tests have the true actual source
L1 limit. The positive Radon measure, its support and every smooth/continuous
comparison are internally produced; the upstream orbital L1 remains OWN. -/
theorem source_actual_continuous_multiplier_radon_L1
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam))
    (hOrb : actualOrbitalL1Target G H A gs ns lam) (b : HuangBump) :
    ∃! mu : Measure AboveOne,mu.Regular ∧ IsLocallyFiniteMeasure mu ∧
      mu {x : AboveOne | huangMultiplierA b<x.val}=0 ∧
      (∀ phi : MultiplierTest,(∫ x : AboveOne,phi x ∂mu)=multiplierValue S b gs ns phi) ∧
      ∀ f : CompactlySupportedContinuousMap AboveOne ℝ,
        (∀ᶠ i in atTop,Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
          exceptionalStatistic S b X (rayZeroExtend f)/(gs i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
        Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
          |exceptionalStatistic S b X (rayZeroExtend f)/(gs i : ℝ)-(∫ x : AboveOne,f x ∂mu)|
          ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨mu,hmu,hmuLocal,hmuTest⟩ := source_actual_multiplier_radon_L1_exists G H A S RH B W D
    gs ns hg lam hlam hdensity hOrb b
  let : IsLocallyFiniteMeasure mu := hmuLocal
  have hTests : ∀ phi : MultiplierTest,(∫ x : AboveOne,phi x ∂mu)=multiplierValue S b gs ns phi :=
    fun phi => (hmuTest phi).1
  have hSupport := represented_multiplier_supported_upper S b gs ns mu hTests
  have hProb := eventual_actual_wp_probability G gs ns hg lam hlam hdensity
  refine ⟨mu,⟨hmu,hmuLocal,hSupport,hTests,?_⟩,?_⟩
  · intro f
    exact continuous_ray_L1_of_actual_smooth_L1 S RH b gs ns mu hProb
      (fun phi => ⟨(hmuTest phi).2.1,(hmuTest phi).2.2⟩) f
  · intro nu hnu
    let : IsLocallyFiniteMeasure nu := hnu.2.1
    apply locally_finite_measure_eq_of_multiplier_tests nu mu
    intro phi
    exact (hnu.2.2.2.1 phi).trans (hTests phi).symm

end WP.V5.Spectral.PhysicalEnergy
