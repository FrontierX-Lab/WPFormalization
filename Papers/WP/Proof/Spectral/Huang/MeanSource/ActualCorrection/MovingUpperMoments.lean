import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.MovingFractionalTail
import Papers.WP.Proof.Spectral.Hecke.Scalar.BoundedMomentTailComparison
import Papers.WP.Proof.Spectral.Hecke.Scalar.RealPowerMoments

/-! Upper bound of (16.10) by integrating the original physical deficit tail. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof
open WP.V5.Spectral.ActualMovingTests WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.HeckeScalarProof
open WP.V5.Spectral.HeckeProfileProof WP.V5.Spectral.HeckeTailMomentProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.ActualSourceNoncompact WP.V5.Stage1.CriticalActualGap
open Real Filter MeasureTheory Set Asymptotics
open scoped _root_.Topology ENNReal

private def sharpMomentCutoff (r x : ℝ) : ℝ := smoothTransition ((x-r)/(1-r))

private theorem sharpMomentCutoff_zero {r x : ℝ} (hr : r < 1) (hx : x ≤ r) : sharpMomentCutoff r x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hr.le))

private theorem sharpMomentCutoff_isMomentCutoff {r : ℝ} (hr : r < 1) (hr₁ : 1/2 ≤ r) :
    IsMomentCutoff (sharpMomentCutoff r) := by
  refine ⟨smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _),
    fun x => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,
    fun _ hx => sharpMomentCutoff_zero hr (hx.trans hr₁),?_⟩
  intro x hx
  apply smoothTransition.one_of_one_le
  apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
  linarith only [hx]

private def edgeProfileExtension (y : ℝ) := edgeProfile (max 0 y)

private theorem edgeProfileExtension_continuous : Continuous edgeProfileExtension :=
  edgeProfile_continuousOn.comp_continuous (continuous_const.max continuous_id) (fun y => mem_Ici.mpr (le_max_left 0 y))

private theorem edgeProfileExtension_pos (y : ℝ) : 0 < edgeProfileExtension y :=
  (edgeProfile_bounds _ (le_max_left _ _)).1

private theorem edge_profile_sharp_cutoff_tail (r v p : ℝ) (hr : 0 < r) (hr₁ : r < 1)
    (hv : 0 < v) (hp : 0 < p) :
    (∫ y in Ioi (0:ℝ), sharpMomentCutoff r (edgeProfile y/v)) ≤
      (volume.restrict (Ici (0:ℝ))).real {y | v^p < (edgeProfileExtension y/r)^p} := by
  let ν := (volume : Measure ℝ).restrict (Ici (0:ℝ))
  let E := {y : ℝ | v^p < (edgeProfileExtension y/r)^p}
  let χ := sharpMomentCutoff r
  let f (y : ℝ) := χ (edgeProfile y/v)
  obtain ⟨C,hC,hCover⟩ := actual_edge_profile_majorant
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const ((edgeProfileExtension_continuous.measurable.div_const _).pow_const p)
  have hESub : E ∩ Ici (0:ℝ) ⊆ Icc 0 (C/(r*v)) := by
    rintro y ⟨hy,hy₀⟩
    have hy' : v < edgeProfile y/r := by
      have h' := (rpow_lt_rpow_iff hv.le (div_nonneg (edgeProfileExtension_pos y).le hr.le) hp).mp hy
      simpa only [edgeProfileExtension,max_eq_right (mem_Ici.mp hy₀)] using h'
    have h := (lt_div_iff₀ hr).mp hy'
    have hden : 0 < 1+y := by linarith [show 0 ≤ y from hy₀]
    have h' := (lt_div_iff₀ hden).mp (h.trans_le (hCover y hy₀))
    refine ⟨hy₀,(le_div_iff₀ (mul_pos hr hv)).mpr ?_⟩
    nlinarith only [show v*r*(1+y)<C from h',mul_pos hv hr]
  have hFinite : ν E ≠ ∞ := by
    rw [Measure.restrict_apply hE]
    exact ((measure_mono hESub).trans_lt isCompact_Icc.measure_lt_top).ne
  have hMono (y : ℝ) (hy : y ∈ Ici (0:ℝ)) : f y ≤ E.indicator (fun _ => (1:ℝ)) y := by
    by_cases hy' : y ∈ E
    · rw [indicator_of_mem hy']
      exact smoothTransition.le_one _
    · rw [indicator_of_notMem hy']
      apply le_of_eq
      apply sharpMomentCutoff_zero hr₁
      apply (div_le_iff₀ hv).mpr
      by_contra! h
      apply hy'
      apply rpow_lt_rpow hv.le _ hp
      rw [edgeProfileExtension,max_eq_right (mem_Ici.mp hy)]
      exact (lt_div_iff₀ hr).mpr (by simpa only [mul_comm] using h)
  have hχC : Continuous χ :=
    smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _)
  have hM : AEStronglyMeasurable f ν :=
    (hχC.comp_continuousOn (edgeProfile_continuousOn.div_const v)).aestronglyMeasurable measurableSet_Ici
  have hInd : Integrable (E.indicator (fun _ => (1:ℝ))) ν :=
    (integrable_indicator_iff hE).mpr (integrableOn_const (hs := hFinite))
  have hInt : Integrable f ν := by
    refine hInd.mono' hM ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f y from smoothTransition.nonneg _)]
    exact hMono y hy
  rw [← integral_Ici_eq_integral_Ioi,← integral_indicator_one (μ:=ν) hE]
  refine integral_mono_ae hInt hInd ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  exact hMono y hy

private theorem superlinear_moment_le_of_physical_tails {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Ω → ℝ) (hD : Measurable D)
    (hDB : ∀ X, 0 ≤ D X ∧ D X ≤ 1/4) (r b p β err : ℝ)
    (hr₀ : 0 < r) (hr : r < 1) (hb : 0 < b) (hp : 1 < p) (hβ : 0 ≤ β) (hErr : 0 ≤ err)
    (hT : ∀ v ∈ Icc b (1/4:ℝ),
      μ.real {X | v ≤ D X} ≤ β*(∫ y in Ioi (0:ℝ), sharpMomentCutoff r (edgeProfile y/v))+err) :
    (∫ X,(D X)^p ∂μ) ≤ b^p+β*((∫ y in Ici (0:ℝ),(edgeProfile y)^p)/r^p)+err := by
  let ν := (volume : Measure ℝ).restrict (Ici (0:ℝ))
  let V (y : ℝ) := (edgeProfileExtension y/r)^p
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hVfun (y : ℝ) (hy : y ∈ Ici (0:ℝ)) : V y = (edgeProfile y)^p/r^p := by
    dsimp only [V,edgeProfileExtension]
    rw [max_eq_right (mem_Ici.mp hy),div_rpow (edgeProfile_bounds y hy).1.le hr₀.le]
  have hV : Integrable V ν := by
    have hh : Integrable (fun y => (edgeProfile y)^p/r^p) ν :=
      (actual_edge_profile_rpow_integrable p hp).div_const (r^p)
    apply hh.congr
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    exact (hVfun y hy).symm
  have hVM : (∫ y,V y ∂ν) = (∫ y in Ici (0:ℝ), (edgeProfile y)^p)/r^p := by
    change (∫ y in Ici (0:ℝ), V y) = _
    rw [setIntegral_congr_fun measurableSet_Ici hVfun,integral_div]
  have hV₀ : 0 ≤ᵐ[ν] V :=
    Eventually.of_forall fun y => rpow_nonneg (div_nonneg (edgeProfileExtension_pos y).le hr₀.le) _
  have hUpper := bounded_moment_le_of_tail_comparison μ ν (fun X => (D X)^p) V
    ((1/4:ℝ)^p) (b^p) β err (hD.pow_const p)
    (fun X => ⟨rpow_nonneg (hDB X).1 _,rpow_le_rpow (hDB X).1 (hDB X).2 hp₀.le⟩)
    hV hV₀ (rpow_nonneg hb.le _) (rpow_nonneg (by norm_num) _) hβ hErr ?_
  · rw [hVM] at hUpper
    have hOne : (1/4:ℝ)^p ≤ 1 := by
      simpa only [one_rpow] using rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) ≤ 1) hp₀.le
    nlinarith only [hUpper,mul_nonneg hErr (sub_nonneg.mpr hOne)]
  · intro t ht
    let v := t^(1/p)
    have ht₀ : 0 < t := (rpow_pos_of_pos hb p).trans ht.1
    have hv : 0 < v := rpow_pos_of_pos ht₀ _
    have hvExp : v^p = t := by
      dsimp only [v]
      rw [← rpow_mul ht₀.le,one_div_mul_cancel hp₀.ne',rpow_one]
    have hv₂ : b ≤ v := by
      by_contra! h
      have h' := rpow_lt_rpow hv.le h hp₀
      rw [hvExp] at h'
      exact (not_lt_of_ge ht.1.le) h'
    have hv₄ : v ≤ 1/4 := by
      by_contra! h
      have h' := rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1/4) h hp₀
      rw [hvExp] at h'
      exact (not_lt_of_ge ht.2) h'
    have hSub : {X | t < (D X)^p} ⊆ {X | v ≤ D X} := by
      intro X hX
      have h' : v^p < (D X)^p := by rw [hvExp]; exact hX
      exact ((rpow_lt_rpow_iff hv.le (hDB X).1 hp₀).mp h').le
    have hCut := edge_profile_sharp_cutoff_tail r v p hr₀ hr hv hp₀
    rw [hvExp] at hCut
    exact (measureReal_mono hSub).trans ((hT v ⟨hv₂,hv₄⟩).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hCut hβ) _))

/-- The upper limit in (16.10), on the actual uncapped first positive gap,
for every real power larger than one. -/
theorem actual_source_superlinear_gap_moment_upper {P : PsiTheory}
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
    (p : ℝ) (hp : 1 < p) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ g in atTop,
      (∫ X, (1/4-sourceActualGap W hG g (n g) X)^p ∂wpProbability G g (n g)) /
        (cuspScale g (n g))^2 ≤ edgeIntensityConstant*(∫ y in Ici (0:ℝ), (edgeProfile y)^p) + ε := by
  let c g := cuspScale g (n g)
  let κ := edgeIntensityConstant
  let M := ∫ y in Ici (0:ℝ), (edgeProfile y)^p
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hκ : 0 < κ := by dsimp only [κ,edgeIntensityConstant]; positivity
  have hM : 0 ≤ M := setIntegral_nonneg measurableSet_Ici fun y hy =>
    rpow_nonneg (edgeProfile_bounds y hy).1.le _
  intro ε hε
  have hTendsto : Tendsto (fun r : ℝ => κ * (M/r^p)) (𝓝[<] (1:ℝ)) (𝓝 (κ*M)) := by
    have h := ((continuousAt_const (y := κ)).mul
      ((continuousAt_const (y := M)).div (Real.continuousAt_rpow_const 1 p (Or.inr hp₀.le))
        (by simp))).tendsto
    change Tendsto (fun r : ℝ => κ*(M/r^p)) (𝓝 (1:ℝ)) (𝓝 (κ*(M/(1:ℝ)^p))) at h
    rw [one_rpow,div_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hClose := hTendsto.eventually (gt_mem_nhds (show κ*M < κ*M+ε/2 by linarith))
  let : (𝓝[<] (1:ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  obtain ⟨r,hr,hr₁,hR⟩ := (show ∀ᶠ r in 𝓝[<] (1:ℝ), r < 1 ∧ 1/2 < r ∧ κ*(M/r^p)<κ*M+ε/2 from by
    filter_upwards [self_mem_nhdsWithin (s:=Iio (1:ℝ)),
      (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1)).filter_mono nhdsWithin_le_nhds,hClose] with r h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩).exists
  have hr₀ : 0 < r := (by norm_num : (0:ℝ) < 1/2).trans hr₁
  obtain ⟨ρ,C,hρ,hC,h⟩ := actual_source_physical_gap_tail_cutoff_bound G H A B W D hG Q S R b
    FS BG J PC n hc hPos hLog (sharpMomentCutoff r) (sharpMomentCutoff_isMomentCutoff hr hr₁.le)
  obtain ⟨η,hη,hηEq⟩ := inverse_scale_power_subpower c hPos hLog C hC 2
  have hErrorRate : Tendsto (fun g : ℕ => (g:ℝ)^(-(ρ/2))) atTop (𝓝 0) := by
    have hInv := (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (show 0 < ρ/2 by positivity))).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    exact hInv.congr (fun g => (rpow_neg (Nat.cast_nonneg g) _).symm)
  have hSmallRate : Tendsto (fun g : ℕ => ((c g)^2)^(p-1)) atTop (𝓝 0) := by
    have hc2 : Tendsto (fun g => (c g)^2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using hc.pow 2
    have hz := (Real.continuousAt_rpow_const 0 (p-1) (Or.inr (sub_pos.mpr hp).le)).tendsto.comp hc2
    change Tendsto (fun g : ℕ => ((c g)^2)^(p-1)) atTop (𝓝 ((0:ℝ)^(p-1))) at hz
    rw [zero_rpow (sub_pos.mpr hp).ne'] at hz
    exact hz
  filter_upwards [h,hPos,actual_scaled_gap_bounded_measurable hG Q n hPos,hηEq,
    hη.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ρ/2)),eventually_ge_atTop (3:ℕ),
    hErrorRate.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε/4)),
    hSmallRate.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε/4))]
    with g hGtail hcg hYdata hηg hηSmall hg hrErr hrSmall
  have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
  have hg₀ := zero_lt_one.trans_le hg₁
  have hc₂ := sq_pos_of_pos hcg
  let μ := wpProbability G g (n g)
  let D₀ (X : G.Moduli g (n g) (fun _=>0)) := 1/4-sourceActualGap W hG g (n g) X
  let α := ((n g:ℝ)*(n g-1)/g)
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  let : IsProbabilityMeasure μ := wpProbability_isProbabilityMeasure G g (n g) hs (Q.uniformRegularity.1 g (n g) hs)
  have hns : 1 ≤ n g := by
    by_contra! h
    have he : n g = 0 := by omega
    simp only [cuspScale,he,Nat.cast_zero,zero_div,lt_irrefl] at hcg
  have hn : 1 ≤ (n g:ℝ) := by exact_mod_cast hns
  have hα₀ : 0 ≤ α := div_nonneg (mul_nonneg (zero_le_one.trans hn) (sub_nonneg.mpr hn)) hg₀.le
  have hα : α ≤ (c g)^2 := by
    dsimp only [α,c,cuspScale]
    rw [div_pow,sq_sqrt hg₀.le]
    exact div_le_div_of_nonneg_right (by nlinarith only [hn]) hg₀.le
  obtain ⟨hY,hYB⟩ := hYdata
  have hD : Measurable D₀ := by
    have he : D₀ = fun X => (D₀ X/(c g)^2)*(c g)^2 := funext fun _ => (div_mul_cancel₀ _ hc₂.ne').symm
    rw [he]
    exact hY.mul_const _
  have hDB (X : G.Moduli g (n g) (fun _=>0)) : 0 ≤ D₀ X ∧ D₀ X ≤ 1/4 := by
    obtain ⟨h₁,h₂⟩ := hYB X
    exact ⟨by simpa only [zero_mul] using (le_div_iff₀ hc₂).mp h₁,
      (div_le_div_iff_of_pos_right hc₂).mp h₂⟩
  let err := C*(g:ℝ)^(-ρ)
  have hUpper := superlinear_moment_le_of_physical_tails μ D₀ hD hDB r ((c g)^2) p (α*κ) err
    hr₀ hr hc₂ hp (mul_nonneg hα₀ hκ.le) (by dsimp only [err]; positivity)
    (fun v hv => (hGtail v hv).2.1.trans (hGtail v hv).2.2)
  have hErr : err/(c g)^2 ≤ (g:ℝ)^(-(ρ/2)) := by
    have he : C*(1/(c g)^2) = (g:ℝ)^(η g) := by
      simpa only [zpow_neg,zpow_natCast,one_div] using hηg
    dsimp only [err]
    calc
      _ = (C*(1/(c g)^2))*(g:ℝ)^(-ρ) := by ring
      _ = (g:ℝ)^(η g-ρ) := by rw [he,rpow_sub hg₀,div_eq_mul_inv,rpow_neg hg₀.le]
      _ ≤ _ := rpow_le_rpow_of_exponent_le hg₁ (by linarith only [hηSmall])
  have hScale : ((c g)^2)^p/(c g)^2 = ((c g)^2)^(p-1) := by
    rw [rpow_sub hc₂,rpow_one]
  have hModel : α*κ*(M/r^p)/(c g)^2 ≤ κ*(M/r^p) := by
    apply (div_le_iff₀ hc₂).mpr
    calc
      _ ≤ (c g)^2*κ*(M/r^p) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα hκ.le)
        (div_nonneg hM (rpow_nonneg hr₀.le _))
      _ = _ := by ring
  change (∫ X,(D₀ X)^p ∂μ)/(c g)^2 ≤ κ*M+ε
  calc
    _ ≤ (((c g)^2)^p+α*κ*(M/r^p)+err)/(c g)^2 := div_le_div_of_nonneg_right hUpper hc₂.le
    _ ≤ _ := by
      rw [add_div,add_div,hScale]
      linarith only [hModel,hR,hrErr,hrSmall,hErr]

end WP.V5.Spectral.ActualMeanCorrection
