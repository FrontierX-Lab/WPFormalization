import Papers.WP.Proof.Spectral.FixedEnergy.PrefixMean
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingGoodMomentLower
import Papers.WP.Proof.Spectral.CriticalMatching.SharpCountMatching.CountEvents
import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.SourceGap

/-! The fixed-deficit probability and conditional one-mode clauses of (16.7).
The remaining paper premises are stated for the actual retained cuffs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Stage1.FixedEnergy

open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.NativeFullAssembly
open WP.V5.Spectral.HeckeProfileProof WP.V5.Spectral.HeckeTailMomentProof
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.SharpCountMatching
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.ActualSourceNoncompact WP.V5.Stage1.CriticalActualGap
open Set MeasureTheory Filter Real
open scoped _root_.Topology ENNReal

private theorem one_mode_probability_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (N : Ω → ℕ) (hN : Measurable N)
    (hI : Integrable (fun X => (N X:ℝ)) μ) :
    μ.real {X | 0 < N X} ≤ (∫ X,(N X:ℝ) ∂μ) ∧
      2*μ.real {X | 0 < N X}-(∫ X,(N X:ℝ) ∂μ) ≤ μ.real {X | N X=1} ∧
      μ.real {X | N X=1} ≤ μ.real {X | 0 < N X} := by
  let A := {X | 0 < N X}
  let B := {X | N X=1}
  let f := A.indicator (fun _ => (1:ℝ))
  let b := B.indicator (fun _ => (1:ℝ))
  have hA : MeasurableSet A := measurableSet_lt measurable_const hN
  have hB : MeasurableSet B := measurableSet_eq_fun hN measurable_const
  have hFA : Integrable f μ := (integrable_const _).indicator hA
  have hFB : Integrable b μ := (integrable_const _).indicator hB
  have ha : (∫ X,f X ∂μ)=μ.real A := integral_indicator_one hA
  have hb : (∫ X,b X ∂μ)=μ.real B := integral_indicator_one hB
  have hL (X : Ω) : f X ≤ (N X:ℝ) := by
    dsimp only [f]
    by_cases hX : X ∈ A
    · rw [indicator_of_mem hX]
      exact_mod_cast (show 1 ≤ N X from hX)
    · rw [indicator_of_notMem hX]
      exact Nat.cast_nonneg _
  have hU (X : Ω) : 2*f X ≤ (N X:ℝ)+b X := by
    dsimp only [f,b]
    by_cases hX : X ∈ A
    · have hp : 0 < N X := hX
      rw [indicator_of_mem hX,mul_one]
      by_cases h1 : X ∈ B
      · have h' : N X = 1 := h1
        rw [indicator_of_mem h1,h']
        norm_num
      · have h' : N X ≠ 1 := h1
        rw [indicator_of_notMem h1,add_zero]
        exact_mod_cast (show 2 ≤ N X by omega)
    · rw [indicator_of_notMem hX,mul_zero]
      exact add_nonneg (Nat.cast_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have hP := integral_mono hFA hI hL
  rw [ha] at hP
  have hQ := integral_mono (hFA.const_mul (2:ℝ)) (hI.add hFB) hU
  change (∫ X,2*f X ∂μ) ≤ ∫ X,(N X:ℝ)+b X ∂μ at hQ
  rw [integral_const_mul,integral_add (f:=fun X => (N X:ℝ)) (g:=b) hI hFB,ha,hb] at hQ
  exact ⟨hP,sub_le_iff_le_add.mpr (hQ.trans_eq (add_comm _ _)),
    measureReal_mono fun X hX => show 0 < N X by rw [show N X=1 from hX]; decide⟩

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : HuangCarrierGeometry G H} {B : SourceBundle A.ambient A.complete_domain}
  (W : ClassicalWPSource B) (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)

theorem physical_prefix_eq_actual_gap_event {g n : ℕ} (hs : WP.Stable g n) (hn : 0 < n)
    (t : ℝ) (ht : 0 < t) :
    let ht' : 1/4-t < (1/4:ℝ) := sub_lt_self _ ht
    Measurable (fun X : G.Moduli g n (fun _=>0) => 1/4-sourceActualGap W hG g n X) ∧
      {X | 0 < sourcePositiveCountNat W hG Q g n (1/4-t) ht' X} =
        {X | t ≤ 1/4-sourceActualGap W hG g n X} := by
  let D (X : G.Moduli g n (fun _=>0)) := 1/4-sourceActualGap W hG g n X
  have ht' : 1/4-t < (1/4:ℝ) := sub_lt_self _ ht
  have hGap (X : G.Moduli g n (fun _=>0)) :
      firstGap (sourceActualPoint W hG Q g n X) = sourceActualGap W hG g n X := by
    rw [sourceActualPoint_of_stable W hG Q g n hs,sourceActualGap,dite_eq_left hs]
    exact firstGap_actual_measure (sourceLift W g n hs X).group (hG g n hs X)
      (Q.lowCounting g n hs X) (actual_source_cusp_not_compact W g n hs X hn)
  have hD : Measurable D := by
    have he : D = fun X => 1/4-firstGap (sourceActualPoint W hG Q g n X) :=
      funext fun X => congrArg (fun q => (1/4:ℝ)-q) (hGap X).symm
    rw [he]
    exact measurable_const.sub (firstGap_measurable.comp (sourceActualPoint_measurable W hG Q g n))
  refine ⟨hD,?_⟩
  ext X
  have hm := sourcePositiveCountNat_cast W hG Q g n (1/4-t) ht' X
  rw [sourcePositiveCount_of_stable W hG Q g n hs (1/4-t) X,← sourceActualPoint_of_stable W hG Q g n hs] at hm
  have hV := ModelGap.firstGap_gt_iff_prefix_void (sourceActualPoint W hG Q g n X) _ ht'
  rw [hGap,← hm,Nat.cast_eq_zero] at hV
  change 0 < sourcePositiveCountNat W hG Q g n (1/4-t) ht' X ↔ t ≤ D X
  rw [Nat.pos_iff_ne_zero]
  dsimp only [D]
  constructor
  · intro hz
    by_contra! hn
    exact hz (hV.mp (by linarith only [hn]))
  · intro hz hz'
    linarith only [hz,hV.mpr hz']

/-- The exact upper mean and integer-count argument turn the original
rare-gap lower limit into all three conclusions of (16.7). -/
theorem wp_actual_rare_gap_probability_and_single_mode_of_lower_limit
    (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (b : HuangBump)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hRare : Tendsto (fun g => (n g:ℝ)/sqrt (g:ℝ)) atTop (𝓝 0))
    (t : ℝ) (ht : 0 < t) (htq : t < 1/4)
    (hLower : ∀ q < edgeIntensityConstant*edgeProfileTailLength t, ∀ᶠ g in atTop,
      q < (wpProbability G g (n g)).real {X | t ≤ 1/4-sourceActualGap W hG g (n g) X}/((n g:ℝ)^2/g)) :
    let μ g := wpProbability G g (n g)
    let Y g (X : G.Moduli g (n g) (fun _=>0)) := 1/4-sourceActualGap W hG g (n g) X
    let N g := sourcePositiveCountNat W hG Q g (n g) (1/4-t) (sub_lt_self _ ht)
    let s g := (n g:ℝ)^2/g
    Tendsto (fun g => (∫ X,(N g X:ℝ) ∂μ g)/(s g)) atTop (𝓝 (edgeIntensityConstant*edgeProfileTailLength t)) ∧
    Tendsto (fun g => (μ g).real {X | t ≤ Y g X}/(s g)) atTop (𝓝 (edgeIntensityConstant*edgeProfileTailLength t)) ∧
    Tendsto (fun g => (μ g).real {X | t ≤ Y g X ∧ N g X=1}/(μ g).real {X | t ≤ Y g X}) atTop (𝓝 1) := by
  let μ g := wpProbability G g (n g)
  let Y g (X : G.Moduli g (n g) (fun _=>0)) := 1/4-sourceActualGap W hG g (n g) X
  let N g := sourcePositiveCountNat W hG Q g (n g) (1/4-t) (sub_lt_self _ ht)
  let s (g : ℕ) := (n g:ℝ)^2/g
  let κ := edgeIntensityConstant
  let L := κ*edgeProfileTailLength t
  let e : ActualOperator.LowEnergy := ⟨1/4-t,sub_nonneg.mpr htq.le,sub_lt_self _ ht⟩
  let Aev g := {X | t ≤ Y g X}
  let Aone g := {X | t ≤ Y g X ∧ N g X=1}
  have hκ : 0 < κ := by dsimp only [κ,edgeIntensityConstant]; positivity
  have hLt := actual_edge_tail_exact t ht htq
  have hL : 0 < L := mul_pos hκ hLt.1
  have hEv : ∀ᶠ g in atTop, WP.Stable g (n g) ∧ 0 < n g ∧ 0 < s g := by
    filter_upwards [eventually_ge_atTop (3:ℕ),hn.eventually_ge_atTop 1] with g hg hng
    exact ⟨by unfold WP.Stable; omega,by omega,
      div_pos (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))) (Nat.cast_pos.mpr (by omega))⟩
  have hData :
      ∀ᶠ g in atTop, Measurable (Y g) ∧ {X | 0 < N g X} = Aev g := by
    filter_upwards [hEv] with g hg
    exact physical_prefix_eq_actual_gap_event W hG Q hg.1 hg.2.1 t ht
  have hNsym (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) :
      (N g X:ℝ) = actualPositiveEnergyPrefixCount W hG X e := by
    rw [sourcePositiveCountNat_real]
    by_cases hst : WP.Stable g (n g)
    · rw [sourcePositiveCount_of_stable W hG Q g (n g) hst (1/4-t) X,actualPositiveEnergyPrefixCount,dite_eq_left hst]
      rfl
    · simp only [sourcePositiveCount,dite_eq_right hst,ENNReal.toReal_zero,actualPositiveEnergyPrefixCount]
  have hNlimit : Tendsto (fun g => (∫ X,(N g X:ℝ) ∂μ g)/(s g)) atTop (𝓝 L) := by
    have hm : Tendsto (fun g => (∫ X,actualPositiveEnergyPrefixCount W hG X e ∂μ g)/(s g)) atTop (𝓝 L) :=
      actual_rare_deficit_expected_count W hG D S R F BG J PC b id n tendsto_id hn hRare t ht htq
    exact hm.congr (fun g => congrArg (fun q => q/(s g))
      (integral_congr_ae (Eventually.of_forall fun X => (hNsym g X).symm)))
  have hNI : ∀ᶠ g in atTop, Integrable (fun X => (N g X:ℝ)) (μ g) := by
    have hI := (actual_sublinear_expected_closed_prefix W hG D S R F BG J PC b id n tendsto_id hn
      (rare_cusp_density id n tendsto_id hRare) e (sub_pos.mpr htq)).1
    filter_upwards [hI,hEv] with g hIg hg
    have hh : Integrable (fun X => actualPositiveEnergyPrefixCount W hG X e/(s g)) (μ g) := hIg
    apply (hh.mul_const (s g)).congr
    exact Eventually.of_forall fun X => by
      change actualPositiveEnergyPrefixCount W hG X e/(s g)*(s g) = (N g X:ℝ)
      rw [div_mul_cancel₀ _ hg.2.2.ne',hNsym]
  have hB : ∀ᶠ g in atTop,
      (μ g).real (Aev g) ≤ (∫ X,(N g X:ℝ) ∂μ g) ∧
      2*(μ g).real (Aev g)-(∫ X,(N g X:ℝ) ∂μ g) ≤ (μ g).real (Aone g) ∧
      (μ g).real (Aone g) ≤ (μ g).real (Aev g) := by
    filter_upwards [hData,hNI] with g hd hi
    let : IsFiniteMeasure (μ g) := WP.RandomGeometry.wpProbability_isFinite G g (n g)
    have hOne : {X | N g X = 1} = Aone g := by
      ext X
      constructor
      · intro hX
        refine ⟨?_,hX⟩
        change X ∈ Aev g
        rw [← hd.2]
        change 0 < N g X
        rw [show N g X = 1 from hX]
        decide
      · intro hX
        exact hX.2
    have h := one_mode_probability_bounds (μ g) (N g)
      (sourcePositiveCountNat_measurable W hG Q g (n g) (1/4-t) (sub_lt_self _ ht)) hi
    rwa [hd.2,hOne] at h
  have hPlimit : Tendsto (fun g => (μ g).real (Aev g)/(s g)) atTop (𝓝 L) := by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · exact hLower
    · intro z hz
      filter_upwards [hNlimit.eventually (gt_mem_nhds hz),hB,hEv] with g hg hb hgS
      exact (div_le_div_of_nonneg_right hb.1 hgS.2.2.le).trans_lt hg
  have hOlimit : Tendsto (fun g => (μ g).real (Aone g)/(s g)) atTop (𝓝 L) := by
    have hLower := (hPlimit.const_mul (2:ℝ)).sub hNlimit
    rw [show 2*L-L=L by ring] at hLower
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hPlimit
    · filter_upwards [hB,hEv] with g hg hgs
      have hh := div_le_div_of_nonneg_right hg.2.1 hgs.2.2.le
      convert hh using 1
      ring
    · filter_upwards [hB,hEv] with g hg hgs
      exact div_le_div_of_nonneg_right hg.2.2 hgs.2.2.le
  refine ⟨hNlimit,hPlimit,?_⟩
  have hQuot := hOlimit.div hPlimit hL.ne'
  rw [div_self hL.ne'] at hQuot
  refine hQuot.congr' ?_
  filter_upwards [hEv] with g hg
  change ((μ g).real (Aone g)/s g)/((μ g).real (Aev g)/s g) = (μ g).real (Aone g)/(μ g).real (Aev g)
  rw [div_div_div_cancel_right₀ hg.2.2.ne']

/-- The fixed physical rare-gap law and the conditional single-mode law.
The input supplies the fixed-radius retained pants in the original stronger
deficit window, their actual first and ordered second moments, and their
one-vector implication for the true gap. -/
theorem wp_actual_rare_gap_probability_and_single_mode
    (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (b : HuangBump)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hRare : Tendsto (fun g => (n g:ℝ)/sqrt (g:ℝ)) atTop (𝓝 0))
    (t : ℝ) (ht : 0 < t) (htq : t < 1/4)
    (hRetained : ∀ u : ℝ, t < u → u < 1/4 →
      ∃ C : ∀ g (X : G.Moduli g (n g) (fun _=>0)), Finset (H.Primitive g (n g) X),
        let Z g (X : G.Moduli g (n g) (fun _=>0)) := retainedPantsPhysicalCount H (C g X) u
        (∀ᶠ g in atTop,
          Integrable (fun X => (Z g X:ℝ)) (wpProbability G g (n g)) ∧
          Integrable (fun X => ((Z g X).descFactorial 2:ℝ)) (wpProbability G g (n g)) ∧
          (∀ X, 0 < Z g X → t ≤ 1/4-sourceActualGap W hG g (n g) X)) ∧
        Tendsto (fun g => (∫ X,(Z g X:ℝ) ∂wpProbability G g (n g))/((n g:ℝ)^2/g))
          atTop (𝓝 (edgeIntensityConstant * edgeProfileTailLength u)) ∧
        Tendsto (fun g => (∫ X,((Z g X).descFactorial 2:ℝ) ∂wpProbability G g (n g))/((n g:ℝ)^2/g))
          atTop (𝓝 0)) :
    let μ g := wpProbability G g (n g)
    let Y g (X : G.Moduli g (n g) (fun _=>0)) := 1/4-sourceActualGap W hG g (n g) X
    let N g := sourcePositiveCountNat W hG Q g (n g) (1/4-t) (sub_lt_self _ ht)
    let s g := (n g:ℝ)^2/g
    Tendsto (fun g => (∫ X,(N g X:ℝ) ∂μ g)/(s g)) atTop (𝓝 (edgeIntensityConstant*edgeProfileTailLength t)) ∧
    Tendsto (fun g => (μ g).real {X | t ≤ Y g X}/(s g)) atTop (𝓝 (edgeIntensityConstant*edgeProfileTailLength t)) ∧
    Tendsto (fun g => (μ g).real {X | t ≤ Y g X ∧ N g X=1}/(μ g).real {X | t ≤ Y g X}) atTop (𝓝 1) := by
  apply wp_actual_rare_gap_probability_and_single_mode_of_lower_limit W hG Q D S R F BG J PC b n hn hRare t ht htq
  let μ g := wpProbability G g (n g)
  let Y g (X : G.Moduli g (n g) (fun _=>0)) := 1/4-sourceActualGap W hG g (n g) X
  let N g := sourcePositiveCountNat W hG Q g (n g) (1/4-t) (sub_lt_self _ ht)
  let s (g : ℕ) := (n g:ℝ)^2/g
  let κ := edgeIntensityConstant
  let Aev g := {X | t ≤ Y g X}
  have hκ : 0 < κ := by dsimp only [κ,edgeIntensityConstant]; positivity
  have hLt := actual_edge_tail_exact t ht htq
  have hEv : ∀ᶠ g in atTop, WP.Stable g (n g) ∧ 0 < n g ∧ 0 < s g := by
    filter_upwards [eventually_ge_atTop (3:ℕ),hn.eventually_ge_atTop 1] with g hg hng
    exact ⟨by unfold WP.Stable; omega,by omega,
      div_pos (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))) (Nat.cast_pos.mpr (by omega))⟩
  have hData :
      ∀ᶠ g in atTop, Measurable (Y g) ∧ {X | 0 < N g X} = Aev g := by
    filter_upwards [hEv] with g hg
    exact physical_prefix_eq_actual_gap_event W hG Q hg.1 hg.2.1 t ht
  intro z hz
  change z < κ*edgeProfileTailLength t at hz
  have hz' : max 0 (z/κ) < edgeProfileTailLength t :=
    max_lt hLt.1 ((div_lt_iff₀ hκ).mpr (by linarith only [hz]))
  obtain ⟨y,hy,hyt⟩ := exists_between hz'
  have hy₀ : 0 < y := (le_max_left _ _).trans_lt hy
  let u := edgeProfile y
  have htu : t < u := by
    rw [← hLt.2.1]
    exact edgeProfile_strictAntiOn hy₀.le hLt.1.le hyt
  have hu : u < 1/4 := by
    rw [← edgeProfile_at_zero]
    exact edgeProfile_strictAntiOn (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) hy₀.le hy₀
  obtain ⟨hu₀,huEq,_,_⟩ := actual_edge_tail_exact u (ht.trans htu) hu
  have hYu : edgeProfileTailLength u = y :=
    edgeProfile_strictAntiOn.injOn hu₀.le hy₀.le huEq
  have hZ : z < κ*edgeProfileTailLength u := by
    rw [hYu,mul_comm]
    exact (div_lt_iff₀ hκ).mp ((le_max_right _ _).trans_lt hy)
  obtain ⟨C,hC,hFirst,hPair⟩ := hRetained u htu hu
  let Z g (X : G.Moduli g (n g) (fun _=>0)) := retainedPantsPhysicalCount H (C g X) u
  have hRate := hFirst.sub (hPair.div_const (2:ℝ))
  rw [zero_div,sub_zero] at hRate
  filter_upwards [hRate.eventually (lt_mem_nhds hZ),hC,hEv,hData] with g hg hC hgS hd
  let hs := hgS.1
  let : IsProbabilityMeasure (μ g) := wpProbability_isProbabilityMeasure G g (n g) hs (Q.uniformRegularity.1 g (n g) hs)
  have hBon := closed_tail_ge_first_minus_pair (μ g) (Y g) hd.1 (Z g) t hC.2.2 hC.1 hC.2.1
  have hComp := div_le_div_of_nonneg_right hBon hgS.2.2.le
  apply hg.trans_le
  change ((∫ X,(Z g X:ℝ) ∂μ g)/s g)-
    ((∫ X,((Z g X).descFactorial 2:ℝ) ∂μ g)/s g)/2 ≤ (μ g).real (Aev g)/s g
  convert hComp using 1
  ring

end WP.V5.Stage1.FixedEnergy
