import Papers.WP.Proof.Probability.OriginalFiniteExcursionPositiveBridge
import Papers.WP.Proof.Probability.OriginalPositiveBridgeMinimum
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGLifetimeReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ExcursionRadialInterior

/-! The exact positive bridge conditional minimum on the paper's actual
finite lifetime readout, including the reversed terminal window. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WP.V5.Brownian.TangentCoding

open WP.Probability.Wiener

private def clgLeftWindowTime (s : ℝ≥0) : C(Icc (0:ℝ) (s:ℝ),Iic s) :=
  ⟨fun x => ⟨x.val.toNNReal,mem_Iic.mpr (Real.toNNReal_le_iff_le_coe.mpr x.property.2)⟩,by fun_prop⟩

private def clgRightWindowTime (u : ℝ≥0) : C(Icc (0:ℝ) (u:ℝ),Iic u) :=
  ⟨fun x => ⟨u-x.val.toNNReal,mem_Iic.mpr tsub_le_self⟩,by fun_prop⟩

private def clgCompactRadialWindowProjection (s t u : ℝ≥0) (p : RadialWindowTriplet s t u) :
    CLGLifetimeTriplet (s:ℝ) (u:ℝ) :=
  (p.1.comp (clgLeftWindowTime s),p.2.2.2.comp (clgRightWindowTime u),
    compactWienerMinimum t p.2.2.1)

private theorem measurable_clgCompactRadialWindowProjection (s t u : ℝ≥0) :
    Measurable (clgCompactRadialWindowProjection s t u) := by
  have hL : Measurable (fun p : RadialWindowTriplet s t u => p.1.comp (clgLeftWindowTime s)) :=
    ContinuousMap.measurable_iff_eval.mpr fun j =>
      (ContinuousMap.measurable_eval (clgLeftWindowTime s j)).comp measurable_fst
  have hR : Measurable (fun p : RadialWindowTriplet s t u => p.2.2.2.comp (clgRightWindowTime u)) :=
    ContinuousMap.measurable_iff_eval.mpr fun j =>
      (ContinuousMap.measurable_eval (clgRightWindowTime u j)).comp measurable_snd.snd.snd
  exact hL.prodMk (hR.prodMk ((measurable_compactWienerMinimum t).comp measurable_snd.snd.fst))

private theorem clgProjection_eq_finiteLifetimeReadout (s t u : ℝ≥0) (T : ℝ)
    (h : (↑(s+t+u):ℝ) = T) (e : C(ℝ,ℝ)) :
    clgCompactRadialWindowProjection s t u
      (compactRadialWindowTriplet s t u (compactRadialLifetime (s+t+u) e)) =
        clgFiniteLifetimeReadout T (s:ℝ) (u:ℝ) e := by
  have hs : (s:ℝ)+(t:ℝ)+(u:ℝ) = T := by simpa only [NNReal.coe_add] using h
  apply Prod.ext
  · ext j
    change e (↑(j.val.toNNReal):ℝ) = e j.val
    rw [Real.coe_toNNReal _ j.property.1]
  · apply Prod.ext
    · ext j
      change e (↑(s+t+(u-j.val.toNNReal)):ℝ) = e (T-j.val)
      have hj : j.val.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.mpr j.property.2
      rw [NNReal.coe_add,NNReal.coe_add,NNReal.coe_sub hj,Real.coe_toNNReal _ j.property.1]
      congr 1
      linarith only [hs]
    · change sInf (range (fun j : Iic t => e (↑(s+j.val):ℝ))) =
        sInf (e '' Icc (s:ℝ) (T-(u:ℝ)))
      congr 1
      ext z
      constructor
      · rintro ⟨j,rfl⟩
        refine ⟨(↑(s+j.val):ℝ),⟨?_,?_⟩,rfl⟩
        · rw [NNReal.coe_add]
          exact le_add_of_nonneg_right j.val.prop
        · rw [NNReal.coe_add]
          have hj : (j.val:ℝ) ≤ (t:ℝ) := by exact_mod_cast j.property
          linarith only [hj,hs]
      · rintro ⟨r,hr,rfl⟩
        have hr₁ : 0 ≤ r-(s:ℝ) := sub_nonneg.mpr hr.1
        have hr₂ : (r-(s:ℝ)).toNNReal ≤ t := by
          apply Real.toNNReal_le_iff_le_coe.mpr
          linarith only [hr.2,hs]
        refine ⟨⟨(r-(s:ℝ)).toNNReal,mem_Iic.mpr hr₂⟩,?_⟩
        change e (↑(s+(r-(s:ℝ)).toNNReal):ℝ) = e r
        rw [NNReal.coe_add,Real.coe_toNNReal _ hr₁]
        congr 1
        ring

/-- On the actual finite lifetime in CLG coordinates, the two physical
exterior windows are kept and the gap minimum is that of the ordinary
positive scalar bridge between their observed heights. -/
theorem original_clgFiniteLifetimeReadout_positiveBridge_lintegral
    (Λ : ℝ) (hΛ : 0 < Λ) (s t u : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hT : s+t+u = (Λ^4).toNNReal)
    (φ : CLGLifetimeTriplet (s:ℝ) (u:ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    let μ := (scaledExcursionRadialBridgeLaw Λ).toMeasure
    let f := clgFiniteLifetimeReadout (Λ^4) (s:ℝ) (u:ℝ)
    (∫⁻ e, φ (f e) ∂μ) =
      ∫⁻ e, ∫⁻ m, φ ((f e).1,(f e).2.1,compactWienerMinimum t m)
        ∂originalPositiveBridgeKernel t (e (s:ℝ),e (Λ^4-(u:ℝ))) ∂μ := by
  intro μ f
  let D (e : C(ℝ,ℝ)) := compactRadialWindowTriplet s t u (compactRadialLifetime (s+t+u) e)
  let R := clgCompactRadialWindowProjection s t u
  let Φ := φ ∘ R
  let ν := μ.map D
  have hTime : (↑(s+t+u):ℝ) = Λ^4 := by rw [hT,Real.coe_toNNReal _ (by positivity)]
  have hD : Measurable D := (measurable_compactRadialWindowTriplet s t u).comp
    (measurable_compactRadialLifetime (s+t+u))
  have hR : Measurable R := measurable_clgCompactRadialWindowProjection s t u
  have hΦ : Measurable Φ := hφ.comp hR
  have hEq (e : C(ℝ,ℝ)) : R (D e) = f e := clgProjection_eq_finiteLifetimeReadout s t u _ hTime e
  have hH (e : C(ℝ,ℝ)) : compactRadialWindowHeights s t u (D e) =
      (e (s:ℝ),e (Λ^4-(u:ℝ))) := by
    apply Prod.ext
    · rfl
    · change e (↑(s+t):ℝ) = e (Λ^4-(u:ℝ))
      rw [NNReal.coe_add]
      have h := hTime
      rw [NNReal.coe_add,NNReal.coe_add] at h
      congr 1
      linarith only [h]
  have hν : ν = finiteRadialWindowResampledLaw s t u ν :=
    original_scaledExcursion_middle_positiveBridge Λ hΛ s t u hs ht hu hT
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  calc
    _ = ∫⁻ e, Φ (D e) ∂μ := by simp [Φ,hEq]
    _ = ∫⁻ p, Φ p ∂ν := (lintegral_map hΦ hD).symm
    _ = ∫⁻ p, Φ p ∂finiteRadialWindowResampledLaw s t u ν := congrArg (fun M => ∫⁻ p, Φ p ∂M) hν
    _ = ∫⁻ p, resampleCompactRadialMiddle s t u Φ p ∂ν :=
      finiteRadialWindowResampledLaw_lintegral s t u ν Φ hΦ
    _ = ∫⁻ e, resampleCompactRadialMiddle s t u Φ (D e) ∂μ :=
      lintegral_map (measurable_resampleCompactRadialMiddle s t u Φ hΦ) hD
    _ = _ := by
      apply lintegral_congr
      intro e
      unfold resampleCompactRadialMiddle
      rw [hH]
      apply lintegral_congr
      intro m
      have hL := congrArg Prod.fst (hEq e)
      have hRgt := congrArg (fun p : CLGLifetimeTriplet (s:ℝ) (u:ℝ) => p.2.1) (hEq e)
      change φ ((D e).1.comp (clgLeftWindowTime s),(D e).2.2.2.comp (clgRightWindowTime u),
        compactWienerMinimum t m) = _
      change (D e).1.comp (clgLeftWindowTime s) = (f e).1 at hL
      change (D e).2.2.2.comp (clgRightWindowTime u) = (f e).2.1 at hRgt
      rw [hL,hRgt]


private theorem ae_positive_interior_scaledExcursion_at (Λ : ℝ) (hΛ : 0 < Λ)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) (Λ^4)) :
    ∀ᵐ e ∂(scaledExcursionRadialBridgeLaw Λ).toMeasure, 0 < e r := by
  change ∀ᵐ e ∂normalizedExcursionRadialBridgeLaw.toMeasure.map (scaledRadialLifetime Λ), 0 < e r
  apply (ae_map_iff (measurable_scaledRadialLifetime Λ).aemeasurable
    (measurableSet_lt measurable_const (ContinuousMap.measurable_eval r))).2
  filter_upwards [ae_positive_interior_normalizedExcursion] with e hE
  have hT : 0 < Λ^4 := pow_pos hΛ 4
  have hR : r/Λ^4 ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos hr.1 hT,(div_lt_one hT).mpr hr.2⟩
  change 0 < Λ^2 * e (r/Λ^4)
  exact mul_pos (pow_pos hΛ 2) (hE _ hR)

/-- Given the actual two complete end windows, the probability that
the actual gap minimum is strictly above a nonnegative height H is
the precise positive-bridge survival ratio on those windows. -/
theorem original_clgFiniteLifetimeReadout_strictThreshold_lintegral
    (Λ : ℝ) (hΛ : 0 < Λ) (s t u : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hT : s+t+u = (Λ^4).toNNReal)
    (H : ℝ) (hH : 0 ≤ H)
    (φ : C(Icc (0:ℝ) (s:ℝ),ℝ) × C(Icc (0:ℝ) (u:ℝ),ℝ) → ℝ≥0∞)
    (hφ : Measurable φ) :
    let μ := (scaledExcursionRadialBridgeLaw Λ).toMeasure
    let f := clgFiniteLifetimeReadout (Λ^4) (s:ℝ) (u:ℝ)
    (∫⁻ e, φ ((f e).1,(f e).2.1) * (Ioi H).indicator (1:ℝ → ℝ≥0∞) (f e).2.2 ∂μ) =
      ∫⁻ e, φ ((f e).1,(f e).2.1) * positiveBridgeMinimumAboveWeight t
        (e (s:ℝ)) (e (Λ^4-(u:ℝ))) H ∂μ := by
  intro μ f
  let I := (Ioi H).indicator (1:ℝ → ℝ≥0∞)
  let Φ (p : CLGLifetimeTriplet (s:ℝ) (u:ℝ)) := φ (p.1,p.2.1) * I p.2.2
  have hI : Measurable I := measurable_const.indicator measurableSet_Ioi
  have hΦ : Measurable Φ := (hφ.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (hI.comp measurable_snd.snd)
  have hBridge := original_clgFiniteLifetimeReadout_positiveBridge_lintegral Λ hΛ s t u hs ht hu hT Φ hΦ
  change (∫⁻ e, Φ (f e) ∂μ) = _
  rw [hBridge]
  have hTime : (s:ℝ)+(t:ℝ)+(u:ℝ) = Λ^4 := by
    have h := congrArg (fun a : ℝ≥0 => (a:ℝ)) hT
    simpa only [NNReal.coe_add,Real.coe_toNNReal _ (by positivity : 0 ≤ Λ^4)] using h
  have hsR : 0 < (s:ℝ) := by exact_mod_cast hs
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hS : (s:ℝ) ∈ Ioo (0:ℝ) (Λ^4) := ⟨hsR,by linarith only [htR,huR,hTime]⟩
  have hU : Λ^4-(u:ℝ) ∈ Ioo (0:ℝ) (Λ^4) :=
    ⟨by linarith only [hsR,htR,hTime],sub_lt_self _ huR⟩
  apply lintegral_congr_ae
  filter_upwards [ae_positive_interior_scaledExcursion_at Λ hΛ _ hS,
    ae_positive_interior_scaledExcursion_at Λ hΛ _ hU] with e heS heU
  let κ := originalPositiveBridgeKernel t (e (s:ℝ),e (Λ^4-(u:ℝ)))
  let c := φ ((f e).1,(f e).2.1)
  change (∫⁻ m, c * I (compactWienerMinimum t m) ∂κ) =
    c * positiveBridgeMinimumAboveWeight t (e (s:ℝ)) (e (Λ^4-(u:ℝ))) H
  have hTest : Measurable (fun m => I (compactWienerMinimum t m)) :=
    hI.comp (measurable_compactWienerMinimum t)
  rw [lintegral_const_mul c hTest,
    ← lintegral_map hI (measurable_compactWienerMinimum t)]
  unfold I
  rw [lintegral_indicator_one measurableSet_Ioi]
  rw [originalPositiveBridgeKernel_minimum_strictTail t ht _ _ H heS heU hH]


/-- The strict minimum threshold identity in the paper's original real
parameters for the two exterior window lengths. -/
theorem original_clgFiniteLifetimeReadout_strictThreshold
    (Λ a b : ℝ) (hΛ : 0 < Λ) (ha : 0 < a) (hb : 0 < b) (hGap : a+b < Λ^4)
    (H : ℝ) (hH : 0 ≤ H)
    (φ : C(Icc (0:ℝ) a,ℝ) × C(Icc (0:ℝ) b,ℝ) → ℝ≥0∞)
    (hφ : Measurable φ) :
    let t := (Λ^4-(a+b)).toNNReal
    let μ := (scaledExcursionRadialBridgeLaw Λ).toMeasure
    let f := clgFiniteLifetimeReadout (Λ^4) a b
    (∫⁻ e, φ ((f e).1,(f e).2.1) * (Ioi H).indicator (1:ℝ → ℝ≥0∞) (f e).2.2 ∂μ) =
      ∫⁻ e, φ ((f e).1,(f e).2.1) * positiveBridgeMinimumAboveWeight t
        (e a) (e (Λ^4-b)) H ∂μ := by
  lift a to ℝ≥0 using ha.le
  lift b to ℝ≥0 using hb.le
  let t := (Λ^4-((a:ℝ)+(b:ℝ))).toNNReal
  have ht : 0 < t := Real.toNNReal_pos.mpr (sub_pos.mpr hGap)
  have hs : 0 < a := by exact_mod_cast ha
  have hu : 0 < b := by exact_mod_cast hb
  have hTime : a+t+b = (Λ^4).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add,NNReal.coe_add,Real.coe_toNNReal _ (pow_nonneg hΛ.le 4)]
    unfold t
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hGap.le)]
    ring
  exact original_clgFiniteLifetimeReadout_strictThreshold_lintegral
    Λ hΛ a t b hs ht hu hTime H hH φ hφ

end WP.V5.Brownian.TangentCoding
