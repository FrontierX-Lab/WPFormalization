import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.MovingWeightedMean
import Papers.WP.Proof.Spectral.Hecke.Scalar.MovingTestLimit
import Papers.WP.Proof.Spectral.Huang.ActualEta.Identification
import Papers.WP.Proof.Spectral.CriticalMatching.SharpCountMatching.IntensityCDF
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! The canonical eta pairing from (K.4) with its actual physical change of
variables and normalization. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof NormalQuadraticWaist
open WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.HeckeProfileProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Stage1.GoodPantsLowerCount WP.V5.Stage1.HuangPrefixCDF WP.V5.Stage1.SharpCountMatching
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Spectral.ActualMovingTests
open Real Filter Polynomial MeasureTheory Set Asymptotics
open scoped _root_.Topology ENNReal

private theorem physical_waist_to_edge_integral (φ : ℝ → ℝ) (c : ℝ) :
    (∫ s in Ioi (0:ℝ), sinh (s/2)*φ ((1/4-modelEnergy s)/c^2)) =
      ∫ y in Ioi (0:ℝ), φ (edgeProfile y/c^2) := by
  let f (s : ℝ) := 2*(cosh (s/2)-1)
  have hImage : f '' Ioi (0:ℝ) = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨s,hs,rfl⟩
      have hs' : 0 < s/2 := div_pos hs (by norm_num)
      exact mul_pos (by norm_num) (sub_pos.mpr (one_lt_cosh.mpr hs'.ne'))
    · intro hy
      let x : ℝ := 1+y/2
      have hx : 1 < x := by dsimp only [x]; linarith [mem_Ioi.mp hy]
      let s := 2*arcosh x
      have hs : 0 < s := mul_pos (by norm_num) (arcosh_pos hx)
      refine ⟨s,hs,?_⟩
      have h : s/2=arcosh x := by dsimp only [s]; ring
      change 2*(cosh (s/2)-1)=y
      rw [h,cosh_arcosh hx.le]
      dsimp only [x]
      ring
  have hInj : InjOn f (Ioi (0:ℝ)) := by
    intro x hx y hy he
    have he' : cosh (x/2)=cosh (y/2) := by dsimp only [f] at he; linarith
    have hh := cosh_injOn (show x/2 ∈ Ici (0:ℝ) from div_nonneg (mem_Ioi.mp hx).le (by norm_num : (0:ℝ) ≤ 2))
      (show y/2 ∈ Ici (0:ℝ) from div_nonneg (mem_Ioi.mp hy).le (by norm_num : (0:ℝ) ≤ 2)) he'
    linarith
  have hDerivative (s : ℝ) (_hs : s ∈ Ioi (0:ℝ)) : HasDerivWithinAt f (sinh (s/2)) (Ioi 0) s := by
    have h := (hasDerivAt_cosh (s/2)).comp s ((hasDerivAt_id s).div_const (2:ℝ))
    have hh := (h.sub_const 1).const_mul (2:ℝ)
    convert hh.hasDerivWithinAt using 1
    · rfl
    · ring
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDerivative hInj (fun y => φ (edgeProfile y/c^2))
  rw [hImage] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only
  rw [abs_of_nonneg (sinh_nonneg_iff.mpr (div_nonneg hs.le (by norm_num))),smul_eq_mul]
  congr 2
  have hSq : 4+f s = (2*cosh (s/4))^2 := by
    dsimp only [f]
    rw [show s/2=2*(s/4) by ring,cosh_two_mul]
    nlinarith [cosh_sq_sub_sinh_sq (s/4)]
  rw [edgeProfile,hSq,sqrt_sq (mul_nonneg (by norm_num) (cosh_pos _).le),modelEnergy_eq_quarter_sub_waistProfile]
  congr 1
  change 1/4-(1/4-heckeDeficit (2*cosh (s/4))) = heckeDeficit _
  ring

/-- The actual trace test has the literal Hecke-profile pairing with the
canonically identified eta on `(1,a₀]`, preserving the normalization. -/
theorem actual_moving_eta_physical_pairing {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : HuangCarrierGeometry G H} (b : HuangBump) (V : ActualExceptionalRealization G H A b)
    (hEta : V.measureOnReal = physicalModelMultiplierMeasure b)
    (φ : ℝ → ℝ) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hφ : ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0)) (hGap : ∀ t : ℝ, 0 ≤ t → t < a → φ t = 0) :
    (∫ x : AboveOne,x.val*actualMovingTraceXi b φ c x.val ∂V.eta) =
      (1/(4*Real.pi^2))*(∫ y in Ioi (0:ℝ), φ (edgeProfile y/c^2)) := by
  let ψ (x : ℝ) := x*actualMovingTraceXi b φ c x
  have hξ := actual_moving_trace_xi_exceptional b φ a c ha hc hφ hGap
  have hψ : Continuous ψ := continuous_id.mul hξ.1.continuous
  have hGamma : Measurable (fun s : ℝ => exceptionalMultiplier b (modelEnergy s)) :=
    (actual_multiplier_shape b).2.1.measurable.comp WP.V5.Stage1.FunnelSmoothFamily.literal_modelEnergy_continuous.measurable
  let w (s : ℝ) := ENNReal.ofReal (sinh (s/2)/(4*Real.pi^2))
  have hw : Measurable w := by fun_prop
  let Z (s : ℝ) := ψ (exceptionalMultiplier b (modelEnergy s))
  change (∫ x : AboveOne,ψ x.val ∂V.eta) = _
  rw [←V.integral_measureOnReal ψ hψ,hEta,physicalModelMultiplierMeasure,integral_map hGamma.aemeasurable
    hψ.measurable.aestronglyMeasurable]
  change (∫ s, Z s ∂((volume : Measure ℝ).restrict (Ioi 0)).withDensity w) = _
  rw [integral_withDensity_eq_integral_toReal_smul hw (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hπ : 0 < 4*Real.pi^2 := mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)
  have hZero : φ 0 = 0 := hGap _ le_rfl ha
  calc
    _ = ∫ s in Ioi (0:ℝ), (1/(4*Real.pi^2))*(sinh (s/2)*φ ((1/4-modelEnergy s)/c^2)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      have hs0 : 0 < s := hs
      have hβ := actual_model_energy_range ⟨s,hs0⟩
      dsimp only [w,Z,ψ]
      rw [ENNReal.toReal_ofReal (div_nonneg (sinh_nonneg_iff.mpr (div_nonneg hs0.le (by norm_num))) hπ.le),
        smul_eq_mul,actual_moving_trace_test_eval b φ c _ hZero hβ.1 hβ.2]
      ring
    _ = _ := by rw [integral_const_mul,physical_waist_to_edge_integral]

/-- The weighted eta term in (K.4) has the actual moving density limit.
The factor `choose n 2/g` is kept until the final scaling computation. -/
theorem actual_moving_eta_normalized_pairing_tendsto {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : HuangCarrierGeometry G H} (b : HuangBump) (V : ActualExceptionalRealization G H A b)
    (hEta : V.measureOnReal = physicalModelMultiplierMeasure b)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)))
    (φ : ℝ → ℝ) (a : ℝ) (ha : 0 < a) (hφ : ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0))
    (hGap : ∀ t : ℝ, 0 ≤ t → t < a → φ t = 0)
    (hTail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T ≤ t → φ t = V) :
    Tendsto (fun g => ((Nat.choose (n g) 2:ℝ)/(g:ℝ)) *
      (∫ x : AboveOne,x.val*actualMovingTraceXi b φ (cuspScale g (n g)) x.val ∂V.eta)) atTop
      (𝓝 (edgeIntensityConstant*(∫ x in Ioi (0:ℝ), φ x/x^2))) := by
  let c (g : ℕ) := cuspScale g (n g)
  have hL := actual_moving_profile_test_limit φ hφ.continuousOn a ha hGap hTail c hc hPos
  have hn := weak_moving_cusps_tendsto n hPos hLog
  have hInv : Tendsto (fun g => (n g:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp hn)
  have hCoeff : Tendsto (fun g => edgeIntensityConstant*(1-(n g:ℝ)⁻¹)) atTop (𝓝 edgeIntensityConstant) := by
    have hOne : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero,mul_one] using (hOne.sub hInv).const_mul edgeIntensityConstant
  apply (hCoeff.mul hL).congr'
  filter_upwards [hPos,eventually_ge_atTop (1:ℕ),hn.eventually (eventually_ge_atTop (1:ℕ))] with g hg hg₁ hn₁
  rw [actual_moving_eta_physical_pairing b V hEta φ a (c g) ha hg hφ hGap, Nat.cast_choose_two]
  have hg0 : 0 < (g:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : 0 < (n g:ℝ) := Nat.cast_pos.mpr (by omega)
  have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
  dsimp only [c,cuspScale,edgeIntensityConstant]
  rw [div_pow,sq_sqrt hg0.le]
  field_simp [hg0.ne',hn0.ne',hπ]
  ring

end WP.V5.Spectral.ActualMeanCorrection
