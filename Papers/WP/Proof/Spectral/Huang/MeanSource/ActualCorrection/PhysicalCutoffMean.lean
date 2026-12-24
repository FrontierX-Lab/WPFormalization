import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.MovingCountMean
import Papers.WP.Proof.Spectral.Huang.Mean.MovingRetainedTraceLoss
import Papers.WP.Proof.Spectral.Huang.ActualPrefix.ActualMean
import Papers.WP.Proof.Spectral.Hecke.Scalar.EdgeProfileComparability
import Papers.WP.Proof.Spectral.CriticalMatching.SharpCountMatching.CountEvents
import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.SourceGap
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.FixedCuspRadon

/-! The original uniform physical threshold test for the zero-th moment
in (K.24) and the corresponding expected count bound in (K.25). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof NormalQuadraticWaist
open WP.V5.Spectral.ActualMovingTests WP.V5.Spectral.NativeFullAssembly
open WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.HeckeProfileProof WP.V5.Spectral.ActualPrefix
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.ActualSourceNoncompact WP.V5.Stage1.CriticalActualGap
open Real Filter Polynomial MeasureTheory Set Asymptotics
open scoped _root_.Topology ENNReal

private theorem physical_cutoff_reference_bound_aux (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hB : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (γ : ℝ) (hγ : 0 < γ) (hGap : ∀ x, x ≤ γ → χ x = 0)
    (C : ℝ) (hC : 0 < C) (hCover : ∀ y : ℝ, 0 ≤ y → edgeProfile y ≤ C/(1+y))
    (b : ℝ) (hb : 0 < b) :
    0 ≤ (∫ y in Ioi (0:ℝ), χ (edgeProfile y/b)) ∧
    (∫ y in Ioi (0:ℝ), χ (edgeProfile y/b)) ≤ (C/γ)/b := by
  let k := (C/γ)/b
  let f y := χ (edgeProfile y/b)
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hf : ContinuousOn f (Icc 0 k) :=
    hχ.comp_continuousOn ((edgeProfile_continuousOn.mono Icc_subset_Ici_self).div_const b)
  have hEq : (∫ y in Ioi (0:ℝ), f y) = ∫ y in Icc 0 k, f y := by
    rw [← integral_Ici_eq_integral_Ioi]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self
    intro y hy
    have hky : k < y := lt_of_not_ge (fun h => hy.2 ⟨hy.1,h⟩)
    have hDen : 0 < 1+y := by linarith [hy.1]
    change χ (edgeProfile y/b) = 0
    apply hGap
    apply (div_le_iff₀ hb).mpr
    apply (hCover y hy.1).trans
    apply (div_le_iff₀ hDen).mpr
    have hh := (div_lt_iff₀ hγ).mp ((div_lt_iff₀ hb).mp hky)
    nlinarith only [hh,mul_pos hγ hb]
  constructor
  · exact integral_nonneg (fun _ => (hB _).1)
  · rw [hEq]
    calc
      _ ≤ ∫ _y : ℝ in Icc 0 k, (1:ℝ) :=
        setIntegral_mono_on hf.integrableOn_Icc (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
          measurableSet_Icc (fun _ _ => (hB _).2)
      _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_one,measureReal_def,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hk]

private theorem physical_cutoff_reference_bound (χ : ℝ → ℝ) (hχ : IsMomentCutoff χ)
    (C : ℝ) (hC : 0 < C) (hCover : ∀ y : ℝ, 0 ≤ y → edgeProfile y ≤ C/(1+y))
    (b : ℝ) (hb : 0 < b) :
    0 ≤ (∫ y in Ioi (0:ℝ), χ (edgeProfile y/b)) ∧
    (∫ y in Ioi (0:ℝ), χ (edgeProfile y/b)) ≤ 2*C/b := by
  simpa only [show C/(1/2:ℝ) = 2*C by ring] using physical_cutoff_reference_bound_aux χ hχ.1.continuous hχ.2.1
    (1/2) (by norm_num) hχ.2.2.1 C hC hCover b hb

private theorem physical_cutoff_test_nonnegative (b : HuangBump) (χ : ℝ → ℝ) (hχ : ∀ x, 0 ≤ χ x)
    (s x : ℝ) : 0 ≤ x*actualMovingTraceXi b χ s x := by
  have hC := sub_nonneg.mpr (smoothTransition.le_one (x-(huangMultiplierA b+1)))
  rw [actualMovingTraceXi,lawfulXi,lawfulPsi]
  by_cases h : 1 < x
  · rw [ite_eq_right (not_le_of_gt h)]
    exact mul_nonneg (by linarith) (mul_nonneg hC (div_nonneg (hχ _) (by linarith)))
  · rw [ite_eq_left (le_of_not_gt h),zero_div,mul_zero,mul_zero]

private theorem physical_cutoff_pairing (b : HuangBump)
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : HuangCarrierGeometry G H} (V : ActualExceptionalRealization G H A b)
    (hEta : V.measureOnReal = physicalModelMultiplierMeasure b)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (γ : ℝ) (hγ : 0 < γ)
    (hGap : ∀ x, x ≤ γ → χ x = 0) (s : ℝ) (hs : 0 < s) (g n : ℕ) :
    ((Nat.choose n 2:ℝ)/(g:ℝ))*(∫ x : AboveOne,x.val*actualMovingTraceXi b χ s x.val ∂V.eta) =
      ((n:ℝ)*(n-1)/g)*edgeIntensityConstant*(∫ y in Ioi (0:ℝ), χ (edgeProfile y/s^2)) := by
  rw [actual_moving_eta_physical_pairing b V hEta χ γ s hγ hs hχ.contDiffOn
    (fun x _ hx => hGap x hx.le),Nat.cast_choose_two,edgeIntensityConstant]
  have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
  ring

/-- Uniform evaluation of a fixed nonnegative bounded physical trace test
vanishing near zero and constant at infinity. -/
theorem actual_source_nonnegative_physical_test_mean_uniform {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hB : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (γ : ℝ) (hγ : 0 < γ) (hZero : ∀ x, x ≤ γ → χ x = 0)
    (L M₀ : ℝ) (hConst : ∀ x, L ≤ x → χ x = M₀) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ g in atTop,
      ∀ v ∈ Icc ((cuspScale g (n g))^2) (1:ℝ),
        Integrable (fun X => exceptionalStatistic S b X (fun x => x*actualMovingTraceXi b χ (sqrt v) x))
          (wpProbability G g (n g)) ∧
        |expectedExceptionalStatistic G S b g (n g) (fun x => x*actualMovingTraceXi b χ (sqrt v) x)-
          ((n g:ℝ)*(n g-1)/g)*edgeIntensityConstant*(∫ y in Ioi (0:ℝ), χ (edgeProfile y/v))| ≤ C*(g:ℝ)^(-ρ) := by
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  obtain ⟨V⟩ := NormalSourceMean.exists_actual_exceptional_realization_of_actual_spectrum G H A B W D S R b d
  have hEta := WP.V5.Spectral.ActualEta.source_actual_exceptional_model_identification G H A b V B W D FS BG J PC
  change V.measureOnReal = physicalModelMultiplierMeasure b at hEta
  obtain ⟨σ,hσ,hUniform⟩ := actual_weighted_trace_uniform_eta_error G H A B W D S R b d V n hc hPos hLog
  have hGap (x : ℝ) (_hx : 0 ≤ x) (h : x < γ) : χ x = 0 := hZero x h.le
  obtain ⟨r,hr,⟨ρ,C,hρ,hC,hRate⟩,hW⟩ := hUniform χ hχ.contDiffOn
    ⟨γ,hγ,hGap⟩ (Or.inr ⟨L,M₀,hConst⟩)
  obtain ⟨K,hK,hCover⟩ := actual_edge_profile_majorant
  let c g := cuspScale g (n g)
  let Q := huangPowerDegree σ
  let δ g := γ*(c g)^2
  let θ := 2*sqrt γ*d.length
  let M := (K/γ)*edgeIntensityConstant+1
  let ρ' := min ρ (σ/2)
  let C' := C+4*M/θ
  have hθ : 0 < θ := by dsimp only [θ]; positivity [d.length_ge_one]
  have hκ : 0 < edgeIntensityConstant := by unfold edgeIntensityConstant; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  have hC' : 0 < C' := by dsimp only [C']; positivity
  have hρ' : 0 < ρ' := lt_min hρ (by linarith)
  have hδ := (hc.pow 2).const_mul γ
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hδ
  have hWeight := moving_retained_mass_loss_tendsto_zero c hPos hLog σ γ d.length hσ hγ
    (zero_lt_one.trans_le d.length_ge_one)
  have hScale := moving_cutoff_degree_times_scale_lower c hPos hLog σ hσ
  refine ⟨ρ',C',hρ',hC',?_⟩
  filter_upwards [hPos,hW,hRate,hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),hScale,
    hδ.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),hWeight.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    (huangPowerDegree_tendsto σ hσ).eventually (eventually_ge_atTop (1:ℕ)),eventually_ge_atTop (3:ℕ)]
      with g hcg hW hRate hr hScale hδ hWeight hQ hg v hv
  have hn : 1 ≤ n g := by
    by_contra! h
    have he : n g = 0 := by omega
    simp only [cuspScale,he,Nat.cast_zero,zero_div,lt_irrefl] at hcg
  have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
  have hg₀ := zero_lt_one.trans_le hg₁
  have hng : 1 ≤ (n g:ℝ) := by exact_mod_cast hn
  have hst : WP.Stable g (n g) := by unfold WP.Stable; omega
  let s := sqrt v
  have hv₀ : 0 < v := (sq_pos_of_pos hcg).trans_le hv.1
  have hs : 0 < s := sqrt_pos.mpr hv₀
  have hsSq : s^2=v := sq_sqrt hv₀.le
  have hsC : c g ≤ s := (le_sqrt hcg.le hv₀.le).mpr hv.1
  have hs₁ : s ≤ 1 := (sqrt_le_iff).mpr ⟨zero_le_one,by nlinarith only [hv.2]⟩
  obtain ⟨hIW,hApprox⟩ := hW s ⟨hsC,hs₁⟩
  rw [physical_cutoff_pairing b V hEta χ hχ γ hγ hZero s hs g (n g),hsSq] at hApprox
  let ξ := actualMovingTraceXi b χ s
  let α := ((n g:ℝ)*(n g-1)/g)
  let model := α*edgeIntensityConstant*(∫ y in Ioi (0:ℝ), χ (edgeProfile y/v))
  have hα₀ : 0 ≤ α := div_nonneg (mul_nonneg (zero_le_one.trans hng) (sub_nonneg.mpr hng)) hg₀.le
  have hα : α ≤ (c g)^2 := by
    dsimp only [α,c,cuspScale]
    rw [div_pow,sq_sqrt hg₀.le]
    exact div_le_div_of_nonneg_right (by nlinarith only [hng]) hg₀.le
  have hRef := physical_cutoff_reference_bound_aux χ hχ.continuous hB γ hγ hZero K hK hCover v hv₀
  have hModel : model ≤ (K/γ)*edgeIntensityConstant := by
    calc
      _ ≤ α*edgeIntensityConstant*((K/γ)/v) := mul_le_mul_of_nonneg_left hRef.2 (mul_nonneg hα₀ hκ.le)
      _ = α/v*((K/γ)*edgeIntensityConstant) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hv₀).mpr (hα.trans hv.1))
  have hWbound : expectedSmoothTrace A B W S R g (n g) b d.length (Q g) (fun x => x*ξ x) ≤ M := by
    have hUpper := (le_abs_self _).trans hApprox
    change expectedSmoothTrace A B W S R g (n g) b d.length (Q g) (fun x => x*ξ x)-model ≤ r g at hUpper
    dsimp only [M]
    linarith only [hUpper,hModel,hr]
  have hξ : ExceptionalTest ξ := actual_moving_trace_xi_exceptional b χ γ s hγ hs hχ.contDiffOn hGap
  have hDom (ell : ℝ) (_hp : 0 < ell) (_hq : ell < 1/4) :
      |exceptionalMultiplier b ell*ξ (exceptionalMultiplier b ell)| ≤ exceptionalMultiplier b ell*ξ (exceptionalMultiplier b ell) := by
    exact le_of_eq (abs_of_nonneg (physical_cutoff_test_nonnegative b χ (fun x => (hB x).1) s _))
  have hStop (ell : ℝ) (hp : 0 < ell) (hq : ell < 1/4) (hE : 1/4-δ g < ell) :
      exceptionalMultiplier b ell*ξ (exceptionalMultiplier b ell) = 0 := by
    have h0 := hZero 0 hγ.le
    rw [actual_moving_trace_test_eval b χ s ell h0 hp hq,hsSq]
    apply hZero
    apply (div_le_iff₀ hv₀).mpr
    dsimp only [δ] at hE
    exact (sub_lt_comm.mp hE).le.trans (mul_le_mul_of_nonneg_left hv.1 hγ.le)
  have hIW' : Integrable (fun X => smoothRemovedTrace A B W S R g (n g) hst X b d.length (Q g) (fun x => x*ξ x))
      (wpProbability G g (n g)) := by
    simpa only [totalSmoothTrace,dite_eq_left hst] using hIW
  have hδ₀ : 0 < δ g := mul_pos hγ (sq_pos_of_pos hcg)
  obtain ⟨hInt,_,hLoss⟩ := actual_moving_expected_unweighting_from_retained_majorant G H A B W S R
    g (n g) (Q g) hg hn hQ b d.length (δ g) d.length_ge_one hδ₀ hδ ξ ξ hξ hDom hStop hIW'
  let m := exp (-(2*sqrt (δ g)*d.length)*(Q g:ℝ))
  have hLoss' : |expectedExceptionalStatistic G S b g (n g) (fun x => x*ξ x)-
      expectedSmoothTrace A B W S R g (n g) b d.length (Q g) (fun x => x*ξ x)| ≤
      (m/(1-m))*expectedSmoothTrace A B W S R g (n g) b d.length (Q g) (fun x => x*ξ x) := by
    simpa only [expectedExceptionalStatistic,expectedSmoothTrace,totalSmoothTrace,dite_eq_left hst,m] using hLoss
  have hM₀ : 0 ≤ m := exp_nonneg _
  have hMf : m < 1/2 := hWeight
  have hExp : m ≤ (2/θ)*(g:ℝ)^(-(σ/2)) := by
    have hZ : (g:ℝ)^(σ/2)/2 ≤ c g*(Q g:ℝ) := hScale
    have hq : 0 < θ*((g:ℝ)^(σ/2)/2) := mul_pos hθ (div_pos (rpow_pos_of_pos hg₀ _) (by norm_num))
    have hq' : θ*((g:ℝ)^(σ/2)/2) ≤ θ*(c g*(Q g:ℝ)) := mul_le_mul_of_nonneg_left hZ hθ.le
    have hq₂ : θ*(c g*(Q g:ℝ)) ≤ exp (θ*(c g*(Q g:ℝ))) := by linarith [Real.add_one_le_exp (θ*(c g*(Q g:ℝ)))]
    have he : m = (exp (θ*(c g*(Q g:ℝ))))⁻¹ := by
      dsimp only [m,δ,θ]
      rw [sqrt_mul hγ.le,sqrt_sq hcg.le,← exp_neg]
      congr 1
      ring
    calc
      _ = (exp (θ*(c g*(Q g:ℝ))))⁻¹ := he
      _ ≤ (θ*((g:ℝ)^(σ/2)/2))⁻¹ := (inv_le_inv₀ (exp_pos _) hq).2 (hq'.trans hq₂)
      _ = _ := by rw [Real.rpow_neg hg₀.le]; field_simp
  have hRatio : m/(1-m) ≤ 2*m := by
    have hDen : 0 < 1-m := by linarith
    apply (div_le_iff₀ hDen).mpr
    nlinarith only [mul_nonneg hM₀ (show 0 ≤ 1-2*m by linarith)]
  have hTrim : |expectedExceptionalStatistic G S b g (n g) (fun x => x*ξ x)-
      expectedSmoothTrace A B W S R g (n g) b d.length (Q g) (fun x => x*ξ x)| ≤
      (4*M/θ)*(g:ℝ)^(-ρ') := by
    have hpow : (g:ℝ)^(-(σ/2)) ≤ (g:ℝ)^(-ρ') := rpow_le_rpow_of_exponent_le hg₁ (neg_le_neg (min_le_right _ _))
    have hρ' : m/(1-m) ≤ (4/θ)*(g:ℝ)^(-ρ') := by
      calc
        _ ≤ 2*m := hRatio
        _ ≤ 2*((2/θ)*(g:ℝ)^(-(σ/2))) := mul_le_mul_of_nonneg_left hExp (by norm_num)
        _ = (4/θ)*(g:ℝ)^(-(σ/2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    calc
      _ ≤ (m/(1-m))*expectedSmoothTrace A B W S R g (n g) b d.length (Q g) (fun x => x*ξ x) := hLoss'
      _ ≤ (m/(1-m))*M := mul_le_mul_of_nonneg_left hWbound (div_nonneg hM₀ (by linarith))
      _ ≤ ((4/θ)*(g:ℝ)^(-ρ'))*M := mul_le_mul_of_nonneg_right hρ' hM.le
      _ = _ := by ring
  refine ⟨hInt,?_⟩
  change |expectedExceptionalStatistic G S b g (n g) (fun x => x*ξ x)-model| ≤ C'*(g:ℝ)^(-ρ')
  apply (abs_sub_le _ (expectedSmoothTrace A B W S R g (n g) b d.length (Q g) (fun x => x*ξ x)) _).trans
  have hpow : (g:ℝ)^(-ρ) ≤ (g:ℝ)^(-ρ') := rpow_le_rpow_of_exponent_le hg₁ (neg_le_neg (min_le_left _ _))
  have hRated := hApprox.trans (hRate.trans (mul_le_mul_of_nonneg_left hpow hC.le))
  exact (add_le_add hTrim hRated).trans_eq (by dsimp only [C']; ring)

/-- Original (K.24) for `p=0`, including threshold-uniform removal of cusp
weights. The exponent, coefficient, and actual integrability all hold
simultaneously for every physical threshold between `c²` and `1/4`. -/
theorem actual_source_physical_cutoff_mean_uniform {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)))
    (χ : ℝ → ℝ) (hχ : IsMomentCutoff χ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ g in atTop,
      ∀ v ∈ Icc ((cuspScale g (n g))^2) (1/4:ℝ),
        Integrable (fun X => exceptionalStatistic S b X (fun x => x*actualMovingTraceXi b χ (sqrt v) x))
          (wpProbability G g (n g)) ∧
        |expectedExceptionalStatistic G S b g (n g) (fun x => x*actualMovingTraceXi b χ (sqrt v) x)-
          ((n g:ℝ)*(n g-1)/g)*edgeIntensityConstant*(∫ y in Ioi (0:ℝ), χ (edgeProfile y/v))| ≤ C*(g:ℝ)^(-ρ) := by
  obtain ⟨ρ,C,hρ,hC,h⟩ := actual_source_nonnegative_physical_test_mean_uniform G H A B W D S R b FS BG J PC
    n hc hPos hLog χ hχ.1 hχ.2.1 (1/2) (by norm_num) hχ.2.2.1 1 1 hχ.2.2.2
  refine ⟨ρ,C,hρ,hC,?_⟩
  filter_upwards [h] with g hg v hv
  exact hg v ⟨hv.1,hv.2.trans (by norm_num)⟩

/-- The exact physical upper bound before replacing the smooth model
profile by its reciprocal majorant. -/
theorem actual_source_physical_gap_tail_cutoff_bound {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)))
    (χ : ℝ → ℝ) (hχ : IsMomentCutoff χ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ g in atTop,
      ∀ v ∈ Icc ((cuspScale g (n g))^2) (1/4:ℝ),
        let N (X : G.Moduli g (n g) (fun _=>0)) := (sourcePositiveCount W hG Q g (n g) (1/4-v) X).toReal
        let μ := wpProbability G g (n g)
        Integrable N μ ∧
        μ.real {X | v ≤ 1/4-sourceActualGap W hG g (n g) X} ≤ (∫ X,N X ∂μ) ∧
        (∫ X,N X ∂μ) ≤ ((n g:ℝ)*(n g-1)/g)*edgeIntensityConstant*
          (∫ y in Ioi (0:ℝ), χ (edgeProfile y/v))+C*(g:ℝ)^(-ρ) := by
  obtain ⟨ρ,C,hρ,hC,h⟩ := actual_source_physical_cutoff_mean_uniform G H A B W D S R b FS BG J PC n hc hPos hLog χ hχ
  refine ⟨ρ,C,hρ,hC,?_⟩
  filter_upwards [h,hPos,eventually_ge_atTop (3:ℕ)] with g h hcg hg v hv
  dsimp only
  have hns : 1 ≤ n g := by
    by_contra! h
    have he : n g = 0 := by omega
    simp only [cuspScale,he,Nat.cast_zero,zero_div,lt_irrefl] at hcg
  have hn : 0 < n g := by omega
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  have hv₀ : 0 < v := (sq_pos_of_pos hcg).trans_le hv.1
  let t := (1/4:ℝ)-v
  let u := (1/4:ℝ)-v/2
  let ψ x := x*actualMovingTraceXi b χ (sqrt v) x
  let μ := wpProbability G g (n g)
  let N (X : G.Moduli g (n g) (fun _=>0)) := (sourcePositiveCount W hG Q g (n g) t X).toReal
  have ht : t < 1/4 := sub_lt_self _ hv₀
  have hu : u < 1/4 := sub_lt_self _ (by positivity)
  have htu : t ≤ u := by dsimp only [t,u]; linarith
  have hψ (x : ℝ) : 0 ≤ ψ x := physical_cutoff_test_nonnegative b χ (fun x => (hχ.2.1 x).1) (sqrt v) x
  have h0 := hχ.2.2.1 0 (by norm_num)
  have hEval (ell : ℝ) (hp : 0 < ell) (hq : ell < 1/4) :
      ψ (exceptionalMultiplier b ell) = χ ((1/4-ell)/v) := by
    dsimp only [ψ]
    rw [actual_moving_trace_test_eval b χ (sqrt v) ell h0 hp hq,sq_sqrt hv₀.le]
  have hOne (ell : ℝ) (hp : 0 < ell) (hE : ell ≤ t) : 1 ≤ ψ (exceptionalMultiplier b ell) := by
    rw [hEval ell hp (hE.trans_lt ht),hχ.2.2.2]
    apply (le_div_iff₀ hv₀).mpr
    dsimp only [t] at hE
    linarith only [hE]
  have hZero (ell : ℝ) (hE : u < ell) (hq : ell < 1/4) : ψ (exceptionalMultiplier b ell) = 0 := by
    have hp : 0 < ell := by dsimp only [u] at hE; linarith [hv.2]
    rw [hEval ell hp hq]
    apply hχ.2.2.1
    apply (div_le_iff₀ hv₀).mpr
    dsimp only [u] at hE
    linarith only [hE]
  obtain ⟨hInt,hMean⟩ := h v hv
  have hPoint := actual_point_prefix_le_smooth_statistic A B W hG S R Q b t u ht hu htu ψ hψ hOne hZero g (n g) hs
  have hCount := actual_prefix_integrable_of_smooth_statistic A B W hG S Q b t ψ hψ g (n g) hs hInt hPoint
  have hN : Integrable N μ ∧ (∫ X,N X ∂μ) ≤ expectedExceptionalStatistic G S b g (n g) ψ := by
    simpa only [N,μ,sourcePositiveCount_of_stable W hG Q g (n g) hs] using hCount
  have hGap (X : G.Moduli g (n g) (fun _=>0)) : firstGap (sourceActualPoint W hG Q g (n g) X) = sourceActualGap W hG g (n g) X := by
    rw [sourceActualPoint_of_stable W hG Q g (n g) hs,sourceActualGap,dite_eq_left hs]
    exact firstGap_actual_measure (sourceLift W g (n g) hs X).group (hG g (n g) hs X)
      (Q.lowCounting g (n g) hs X) (actual_source_cusp_not_compact W g (n g) hs X hn)
  let E := {X : G.Moduli g (n g) (fun _=>0) | v ≤ 1/4-sourceActualGap W hG g (n g) X}
  have hE : MeasurableSet E := by
    have hm : Measurable (sourceActualGap W hG g (n g)) := by
      have he : sourceActualGap W hG g (n g) = firstGap ∘ sourceActualPoint W hG Q g (n g) := funext fun X => (hGap X).symm
      rw [he]
      exact firstGap_measurable.comp (sourceActualPoint_measurable W hG Q g (n g))
    exact measurableSet_le measurable_const (measurable_const.sub hm)
  have hP : μ.real E ≤ ∫ X,N X ∂μ := by
    let : IsFiniteMeasure μ := WP.RandomGeometry.wpProbability_isFinite G g (n g)
    rw [← integral_indicator_one hE]
    apply integral_mono ((integrable_const (1:ℝ)).indicator hE) hN.1
    intro X
    by_cases hX : X ∈ E
    · rw [Set.indicator_of_mem hX]
      have hNZ : sourcePositiveCount W hG Q g (n g) t X ≠ 0 := by
        intro hz
        rw [sourcePositiveCount_of_stable W hG Q g (n g) hs t X,
          ← sourceActualPoint_of_stable W hG Q g (n g) hs X] at hz
        have hg' := (WP.V5.Stage1.ModelGap.firstGap_gt_iff_prefix_void (sourceActualPoint W hG Q g (n g) X) t ht).2 hz
        rw [hGap X] at hg'
        change v ≤ 1/4-sourceActualGap W hG g (n g) X at hX
        dsimp only [t] at hg'
        linarith only [hX,hg']
      let k := WP.V5.Stage1.SharpCountMatching.sourcePositiveCountNat W hG Q g (n g) t ht X
      have hkc : (k:ENNReal) = sourcePositiveCount W hG Q g (n g) t X :=
        WP.V5.Stage1.SharpCountMatching.sourcePositiveCountNat_cast W hG Q g (n g) t ht X
      have hk : k ≠ 0 := fun h => hNZ (by rw [← hkc,h,Nat.cast_zero])
      change (1:ℝ) ≤ (sourcePositiveCount W hG Q g (n g) t X).toReal
      rw [← hkc,ENNReal.toReal_natCast]
      exact_mod_cast (show 1 ≤ k by omega)
    · rw [Set.indicator_of_notMem hX]
      exact ENNReal.toReal_nonneg
  refine ⟨hN.1,hP,hN.2.trans ?_⟩
  have hDirect := (le_abs_self _).trans hMean
  dsimp only [ψ]
  linarith only [hDirect]

/-- Both probability and expected-count inequalities of (K.25) on the
original positive full-multiplicity operator and uncapped actual gap. -/
theorem actual_source_physical_gap_tail_bound {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)))
    (χ : ℝ → ℝ) (hχ : IsMomentCutoff χ) :
    ∃ ρ C K : ℝ, 0 < ρ ∧ 0 < C ∧ 0 < K ∧ ∀ᶠ g in atTop,
      ∀ v ∈ Icc ((cuspScale g (n g))^2) (1/4:ℝ),
        let N (X : G.Moduli g (n g) (fun _=>0)) := (sourcePositiveCount W hG Q g (n g) (1/4-v) X).toReal
        let μ := wpProbability G g (n g)
        Integrable N μ ∧
        μ.real {X | v ≤ 1/4-sourceActualGap W hG g (n g) X} ≤ (∫ X,N X ∂μ) ∧
        (∫ X,N X ∂μ) ≤ K*(cuspScale g (n g))^2/v+C*(g:ℝ)^(-ρ) := by
  obtain ⟨ρ,C,hρ,hC,h⟩ := actual_source_physical_gap_tail_cutoff_bound G H A B W D hG Q S R b FS BG J PC
    n hc hPos hLog χ hχ
  obtain ⟨K,hK,hCover⟩ := actual_edge_profile_majorant
  have hκ : 0 < edgeIntensityConstant := by unfold edgeIntensityConstant; positivity
  refine ⟨ρ,C,2*K*edgeIntensityConstant,hρ,hC,by positivity,?_⟩
  filter_upwards [h,hPos,eventually_ge_atTop (3:ℕ)] with g h hcg hg v hv
  obtain ⟨hI,hP,hCount⟩ := h v hv
  refine ⟨hI,hP,?_⟩
  have hns : 1 ≤ n g := by
    by_contra! h
    have he : n g = 0 := by omega
    simp only [cuspScale,he,Nat.cast_zero,zero_div,lt_irrefl] at hcg
  have hg₀ : 0 < (g:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn₁ : 1 ≤ (n g:ℝ) := by exact_mod_cast hns
  have hv₀ : 0 < v := (sq_pos_of_pos hcg).trans_le hv.1
  have hRef := physical_cutoff_reference_bound χ hχ K hK hCover v hv₀
  let α := ((n g:ℝ)*(n g-1)/g)
  have hα : 0 ≤ α := div_nonneg (mul_nonneg (zero_le_one.trans hn₁) (sub_nonneg.mpr hn₁)) hg₀.le
  have hαc : α ≤ (cuspScale g (n g))^2 := by
    dsimp only [α,cuspScale]
    rw [div_pow,sq_sqrt hg₀.le]
    exact div_le_div_of_nonneg_right (by nlinarith only [hn₁]) hg₀.le
  have hModel : α*edgeIntensityConstant*(∫ y in Ioi (0:ℝ), χ (edgeProfile y/v)) ≤
      (2*K*edgeIntensityConstant)*(cuspScale g (n g))^2/v := by
    calc
      _ ≤ α*edgeIntensityConstant*(2*K/v) := mul_le_mul_of_nonneg_left hRef.2 (mul_nonneg hα hκ.le)
      _ ≤ (cuspScale g (n g))^2*edgeIntensityConstant*(2*K/v) := by gcongr
      _ = _ := by ring
  linarith only [hCount,hModel]


end WP.V5.Spectral.ActualMeanCorrection
