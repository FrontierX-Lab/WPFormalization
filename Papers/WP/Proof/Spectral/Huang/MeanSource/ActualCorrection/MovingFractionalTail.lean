import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.PhysicalCutoffMean
import Papers.WP.Proof.Spectral.Hecke.Scalar.MovingGapFractionalTail
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingFrechetMoments

/-! The uniform-integrability estimate needed for (16.8), on the literal
uncapped normalized gap and its actual Weil–Petersson law. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof
open WP.V5.Spectral.ActualMovingTests WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.HeckeScalarProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.ActualSourceNoncompact WP.V5.Stage1.CriticalActualGap
open WP.V5.Stage1.LiteralCutTransplant WP.Probability
open Real Filter MeasureTheory Set Asymptotics
open scoped _root_.Topology

theorem actual_scaled_gap_bounded_measurable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : HuangCarrierGeometry G H}
    {B : SourceBundle A.ambient A.complete_domain} {W : ClassicalWPSource B}
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (n : ℕ → ℕ) (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g)) :
    ∀ᶠ g in atTop,
      let Y (X : G.Moduli g (n g) (fun _=>0)) := (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2
      Measurable Y ∧ ∀ X, 0 ≤ Y X ∧ Y X ≤ (1/4:ℝ)/(cuspScale g (n g))^2 := by
  filter_upwards [hPos,eventually_ge_atTop (3:ℕ)] with g hcg hg
  let Y (X : G.Moduli g (n g) (fun _=>0)) := (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2
  let cap := (1/4:ℝ)/(cuspScale g (n g))^2
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  have hn : 0 < n g := by
    by_contra! h
    have he : n g = 0 := by omega
    simp only [cuspScale,he,Nat.cast_zero,zero_div,lt_irrefl] at hcg
  have hGap (X : G.Moduli g (n g) (fun _=>0)) : firstGap (sourceActualPoint W hG Q g (n g) X) = sourceActualGap W hG g (n g) X := by
    rw [sourceActualPoint_of_stable W hG Q g (n g) hs,sourceActualGap,dite_eq_left hs]
    exact firstGap_actual_measure (sourceLift W g (n g) hs X).group (hG g (n g) hs X)
      (Q.lowCounting g (n g) hs X) (actual_source_cusp_not_compact W g (n g) hs X hn)
  have hMeasGap : Measurable (sourceActualGap W hG g (n g)) := by
    have he : sourceActualGap W hG g (n g) = firstGap ∘ sourceActualPoint W hG Q g (n g) :=
      funext fun X => (hGap X).symm
    rw [he]
    exact firstGap_measurable.comp (sourceActualPoint_measurable W hG Q g (n g))
  have hY : Measurable Y := (measurable_const.sub hMeasGap).div measurable_const
  have hYBounds (X : G.Moduli g (n g) (fun _=>0)) : 0 ≤ Y X ∧ Y X ≤ cap := by
    have h := firstGap_bounds (sourceActualPoint W hG Q g (n g) X)
    rw [hGap X] at h
    refine ⟨div_nonneg (sub_nonneg.mpr h.2) (sq_nonneg _),?_⟩
    exact div_le_div_of_nonneg_right (sub_le_self _ h.1) (sq_nonneg _)
  exact ⟨hY,hYBounds⟩

/-- The actual moving gap's fractional moment has the original uniform
expected tail. The deterministic cutoff error contributes a vanishing
power of genus even after division by the moving scale. -/
theorem actual_source_fractional_gap_moment_tail {P : PsiTheory}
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
    (χ : ℝ → ℝ) (hχ : IsMomentCutoff χ) (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    ∃ A₀ ρ : ℝ, 0 < A₀ ∧ 0 < ρ ∧ ∀ᶠ g in atTop,
      ∀ K : ℝ, 1 ≤ K →
        let Y (X : G.Moduli g (n g) (fun _=>0)) := (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2
        (∫ X in {X | K < Y X}, (Y X)^p ∂wpProbability G g (n g)) ≤
          A₀*K^(p-1)+(g:ℝ)^(-ρ) := by
  obtain ⟨ρ,C,A₀,hρ,hC,hA,hTail⟩ := actual_source_physical_gap_tail_bound G H A B W D hG Q S R b FS BG J PC
    n hc hPos hLog χ hχ
  let c (g : ℕ) := cuspScale g (n g)
  obtain ⟨η,hη,hηEq⟩ := inverse_scale_power_subpower c hPos hLog C hC 2
  refine ⟨A₀/(1-p),ρ/2,div_pos hA (sub_pos.mpr hp1),by positivity,?_⟩
  filter_upwards [hPos,hTail,actual_scaled_gap_bounded_measurable hG Q n hPos,hηEq,hη.eventually (gt_mem_nhds (by positivity : (0:ℝ)<ρ/2)),
    hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_ge_atTop (3:ℕ)]
      with g hcg hTail hYReady hηEq hη hc₁ hg K hK
  let μ := wpProbability G g (n g)
  let : IsFiniteMeasure μ := WP.RandomGeometry.wpProbability_isFinite G g (n g)
  let Y (X : G.Moduli g (n g) (fun _=>0)) := (1/4-sourceActualGap W hG g (n g) X)/(c g)^2
  let cap := (1/4:ℝ)/(c g)^2
  obtain ⟨hY,hYBounds⟩ := hYReady
  have hYTail (t : ℝ) (ht : t ∈ Icc K cap) : μ.real {X | t ≤ Y X} ≤ A₀/t+C*(g:ℝ)^(-ρ) := by
    have hcg₂ := sq_pos_of_pos hcg
    have ht₁ : 1 ≤ t := hK.trans ht.1
    have ht₀ := zero_lt_one.trans_le ht₁
    have hB : t*(c g)^2 ∈ Icc ((c g)^2) (1/4:ℝ) :=
      ⟨le_mul_of_one_le_left hcg₂.le ht₁,(le_div_iff₀ hcg₂).mp ht.2⟩
    have h := (hTail (t*(c g)^2) hB).2.1.trans (hTail (t*(c g)^2) hB).2.2
    have he : {X | t ≤ Y X} = {X | t*(c g)^2 ≤ 1/4-sourceActualGap W hG g (n g) X} := by
      ext X
      exact le_div_iff₀ hcg₂
    rw [he]
    have hEq : A₀*(c g)^2/(t*(c g)^2) = A₀/t := by
      field_simp [ht₀.ne',hcg.ne']
      exact div_self (show c g ≠ 0 from hcg.ne')
    change μ.real {X | t*(c g)^2 ≤ 1/4-sourceActualGap W hG g (n g) X} ≤
      A₀*(c g)^2/(t*(c g)^2)+C*(g:ℝ)^(-ρ) at h
    simpa only [hEq] using h
  have hbound := fractional_moment_tail_of_inverse_tail μ Y hY cap K p A₀ (C*(g:ℝ)^(-ρ))
    (by dsimp only [cap]; positivity) hK hp hp1 hA.le (by positivity) hYBounds hYTail
  have hCap : cap^p ≤ 1/(c g)^2 := by
    have h₁ : 1 ≤ 1/(c g)^2 := (one_le_div (sq_pos_of_pos hcg)).mpr (by nlinarith [hc₁.le,hcg.le])
    have h₂ : cap ≤ 1/(c g)^2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    exact (rpow_le_rpow (by dsimp only [cap]; positivity) h₂ hp.le).trans
      (by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le h₁ hp1.le)
  have hEta : C*(1/(c g)^2) = (g:ℝ)^(η g) := by
    simpa only [zpow_neg,zpow_natCast,one_div] using hηEq
  have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
  have hg₀ := zero_lt_one.trans_le hg₁
  have hErr : C*(g:ℝ)^(-ρ)*cap^p ≤ (g:ℝ)^(-(ρ/2)) := by
    calc
      _ ≤ C*(g:ℝ)^(-ρ)*(1/(c g)^2) := mul_le_mul_of_nonneg_left hCap (by positivity)
      _ = (C*(1/(c g)^2))*(g:ℝ)^(-ρ) := by ring
      _ = (g:ℝ)^(η g-ρ) := by rw [hEta,rpow_sub hg₀,div_eq_mul_inv,rpow_neg hg₀.le]
      _ ≤ _ := rpow_le_rpow_of_exponent_le hg₁ (by linarith only [hη])
  exact hbound.trans (add_le_add le_rfl hErr)

private def capped_fractional_gap (p K : ℝ) (hp : 0 < p) (hK : 0 ≤ K) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min ((max 0 x)^p) (K^p),
      ((continuous_const.max continuous_id).rpow_const (fun _ => Or.inr hp.le)).min continuous_const⟩ (K^p) (by
    intro x y
    let f (t : ℝ) := min ((max 0 t)^p) (K^p)
    have hh (t : ℝ) : 0 ≤ f t ∧ f t ≤ K^p :=
      ⟨le_min (rpow_nonneg (le_max_left _ _) _) (rpow_nonneg hK _),min_le_right _ _⟩
    change dist (f x) (f y) ≤ K^p
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [(hh x).1,(hh x).2,(hh y).1,(hh y).2])

private theorem capped_fractional_gap_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y) (hPos : ∀ᵐ X ∂μ, 0 ≤ Y X) (p K : ℝ) (hp : 0 < p) (hK : 0 ≤ K)
    (hInt : Integrable (fun X => (Y X)^p) μ) :
    |(∫ X,(Y X)^p ∂μ)-(∫ X,capped_fractional_gap p K hp hK (Y X) ∂μ)| ≤
      ∫ X in {X | K < Y X}, (Y X)^p ∂μ := by
  let f := capped_fractional_gap p K hp hK
  have hC : Integrable (fun X => f (Y X)) μ := boundedContinuousFunction_integrable_comp μ Y hY.aemeasurable f
  have hm : MeasurableSet {X | K < Y X} := measurableSet_lt measurable_const hY
  rw [← integral_sub hInt hC,← integral_indicator hm]
  have hDom : ∀ᵐ X ∂μ, ‖(Y X)^p-f (Y X)‖ ≤ ({X | K < Y X}:Set Ω).indicator (fun X => (Y X)^p) X := by
    filter_upwards [hPos] with X hX
    have hf : f (Y X) = min ((Y X)^p) (K^p) := by
      change min ((max 0 (Y X))^p) (K^p) = _
      rw [max_eq_right hX]
    by_cases h : K < Y X
    · rw [indicator_of_mem (show X ∈ {X | K < Y X} from h),hf,norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      exact sub_le_self _ (le_min (rpow_nonneg hX _) (rpow_nonneg hK _))
    · rw [indicator_of_notMem (show X ∉ {X | K < Y X} from h),hf,
        min_eq_left (rpow_le_rpow hX (le_of_not_gt h) hp.le),sub_self,norm_zero]
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hInt.indicator hm) hDom

/-- The original fractional-moment limit (16.8) on the actual same gap.
Its remaining paper input is the moving Fréchet weak law (16.5). -/
theorem actual_source_fractional_gap_moment_of_frechet_law {P : PsiTheory}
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
    (χ : ℝ → ℝ) (hχ : IsMomentCutoff χ) (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hLaw : LawConverges (fun g => wpProbability G g (n g))
      (fun g X => (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2)
      (movingEdgeFrechetLaw : Measure ℝ) id) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _=>0),
      ((1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2)^p ∂wpProbability G g (n g))
      atTop (𝓝 (edgeIntensityConstant^p*Gamma (1-p))) := by
  obtain ⟨A₀,ρ,hA,hρ,hTail⟩ := actual_source_fractional_gap_moment_tail G H A B W D hG Q S R b FS BG J PC
    n hc hPos hLog χ hχ p hp hp1
  let ν := (movingEdgeFrechetLaw : Measure ℝ)
  let μ (g : ℕ) := wpProbability G g (n g)
  let Y (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) := (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2
  let Z (g : ℕ) := ∫ X,(Y g X)^p ∂μ g
  let cap (g : ℕ) := (1/4:ℝ)/(cuspScale g (n g))^2
  have hY := actual_scaled_gap_bounded_measurable hG Q n hPos
  have hI : ∀ᶠ g in atTop, Integrable (fun X => (Y g X)^p) (μ g) := by
    filter_upwards [hY] with g hg
    let : IsFiniteMeasure (μ g) := WP.RandomGeometry.wpProbability_isFinite G g (n g)
    apply Integrable.of_bound (hg.1.pow_const p).aestronglyMeasurable ((cap g)^p)
    exact Eventually.of_forall fun X => by
      rw [norm_eq_abs,abs_of_nonneg (rpow_nonneg (hg.2 X).1 _)]
      exact rpow_le_rpow (hg.2 X).1 (hg.2 X).2 hp.le
  have hLIntegral := movingEdgeFrechetLaw_fractional_moment p hp hp1
  have hLimitPos : ∀ᵐ x : ℝ ∂ν, 0 ≤ x := by
    apply (ae_iff.mpr (show ν {x : ℝ | ¬0 < x} = 0 from ?_)).mono
    · exact fun _ hx => hx.le
    · rw [show {x : ℝ | ¬0 < x} = Iic 0 by ext x; simp only [mem_ofPred_eq,not_lt,mem_Iic]]
      have hZero := movingEdgeFrechetLaw_cdf 0
      have he : (ν (Iic 0)).toReal = 0 := by simpa [measureReal_def] using hZero
      exact ((ENNReal.toReal_eq_zero_iff _).1 he).resolve_right (measure_ne_top ν _)
  have hLtail : Tendsto (fun k : ℕ => ∫ x in Ioi (k:ℝ), x^p ∂ν) atTop (𝓝 0) := by
    have ht := tendsto_setIntegral_of_antitone (μ:=ν) (f:=fun x : ℝ => x^p)
      (s:=fun k : ℕ => Ioi (k:ℝ)) (fun _ => measurableSet_Ioi)
      (fun i j hij => Ioi_subset_Ioi (by exact_mod_cast hij)) ⟨0,hLIntegral.1.integrableOn⟩
    have he : (⋂ k : ℕ,Ioi (k:ℝ)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨k,hk⟩ := exists_nat_gt x
      exact hk.not_gt (mem_iInter.mp hx k)
    simpa only [he,setIntegral_empty] using ht
  have hNT : Tendsto (fun k : ℕ => A₀*(k:ℝ)^(p-1)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hp1)).comp tendsto_natCast_atTop_atTop).const_mul A₀
    simpa only [Function.comp_def,neg_sub,mul_zero] using h
  have hr : Tendsto (fun g : ℕ => (g:ℝ)^(-ρ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hρ).comp tendsto_natCast_atTop_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε₄ : 0 < ε/4 := by positivity
  obtain ⟨k,hk,hLim,hN⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((hLtail.eventually (gt_mem_nhds hε₄)).and (hNT.eventually (gt_mem_nhds hε₄)))).exists
  let f := capped_fractional_gap p (k:ℝ) hp (Nat.cast_nonneg k)
  have hLF := hLaw f
  have hLerr := capped_fractional_gap_error ν id measurable_id hLimitPos p (k:ℝ) hp (Nat.cast_nonneg k) hLIntegral.1
  filter_upwards [hTail,hY,hI,hr.eventually (gt_mem_nhds hε₄),
    Metric.tendsto_nhds.mp hLF (ε/4) hε₄] with g hT hY hInt hpwr hF
  let : IsFiniteMeasure (μ g) := WP.RandomGeometry.wpProbability_isFinite G g (n g)
  have hErr := capped_fractional_gap_error (μ g) (Y g) hY.1 (Eventually.of_forall fun X => (hY.2 X).1)
    p (k:ℝ) hp (Nat.cast_nonneg k) hInt
  have hSource := hErr.trans (hT k (by exact_mod_cast hk))
  rw [Real.dist_eq] at hF ⊢
  change |(∫ X,f (Y g X) ∂μ g)-(∫ x,f x ∂ν)| < ε/4 at hF
  change |Z g-(∫ X,f (Y g X) ∂μ g)| ≤ _ at hSource
  change |(∫ x,x^p ∂ν)-(∫ x,f x ∂ν)| ≤ _ at hLerr
  rw [hLIntegral.2] at hLerr
  calc
    _ ≤ |Z g-(∫ X,f (Y g X) ∂μ g)| +
        |(∫ X,f (Y g X) ∂μ g)-(∫ x,f x ∂ν)| +
        |(∫ x,f x ∂ν)-edgeIntensityConstant^p*Gamma (1-p)| := by
      linarith only [abs_sub_le (Z g) (∫ X,f (Y g X) ∂μ g) (edgeIntensityConstant^p*Gamma (1-p)),
        abs_sub_le (∫ X,f (Y g X) ∂μ g) (∫ x,f x ∂ν) (edgeIntensityConstant^p*Gamma (1-p))]
    _ < ε := by
      have hLimit : |(∫ x,f x ∂ν)-edgeIntensityConstant^p*Gamma (1-p)| < ε/4 := by
        rw [abs_sub_comm]
        exact hLerr.trans_lt hLim
      linarith only [hSource,hN,hpwr,hF,hLimit]

end WP.V5.Spectral.ActualMeanCorrection
