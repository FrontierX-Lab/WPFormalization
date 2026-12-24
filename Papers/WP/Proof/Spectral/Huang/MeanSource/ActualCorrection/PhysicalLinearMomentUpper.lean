import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.PhysicalPositiveMomentMean
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.MovingFractionalTail
import Papers.WP.Proof.Spectral.Hecke.Scalar.EdgeTruncatedModelMean

/-! The sharp logarithmic upper bound of (16.9) on the actual uncapped
gap, with the original absolute error of order c squared. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof
open WP.V5.Spectral.ActualMovingTests WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.HeckeScalarProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.ActualSourceNoncompact WP.V5.Stage1.CriticalActualGap
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Spectral.ActualPrefix WP.V5.Spectral.ActualDomination
open Real Filter MeasureTheory Set Asymptotics
open scoped _root_.Topology ENNReal

private theorem source_gap_le_physical_linear_moment_cutoff {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (g n : ℕ) (hs : WP.Stable g n) (hn : 0 < n) (X : G.Moduli g n (fun _=>0))
    (χ : ℝ → ℝ) (hχ : IsMomentCutoff χ) (b : ℝ) (hb : 0 < b) :
    1/4-sourceActualGap W hG g n X ≤
      b+physicalSpectralStatistic S X (fun d => d*χ (d/b)) := by
  let D := 1/4-sourceActualGap W hG g n X
  let f (d : ℝ) := d*χ (d/b)
  let C := physicalSpectralStatistic S X f
  have hF₀ (j : ℕ) : 0 ≤ f (physicalSpectralDeficit S X j) :=
    mul_nonneg (physicalSpectralDeficit_bounds S X j).1 (hχ.2.1 _).1
  have hC₀ : 0 ≤ C := tsum_nonneg hF₀
  change D ≤ b+C
  by_cases hDb : D ≤ b
  · linarith
  apply le_trans ?_ (le_add_of_nonneg_left hb.le)
  by_contra! h
  obtain ⟨a,ha,hDa⟩ := exists_between (show max b C < D from max_lt (lt_of_not_ge hDb) h)
  have hba : b < a := (le_max_left _ _).trans_lt ha
  have hCa : C < a := (le_max_right _ _).trans_lt ha
  have ha₀ := hb.trans hba
  have ht : 1/4-a < (1/4:ℝ) := sub_lt_self _ ha₀
  have hGap : firstGap (sourceActualPoint W hG Q g n X) = sourceActualGap W hG g n X := by
    rw [sourceActualPoint_of_stable W hG Q g n hs,sourceActualGap,dite_eq_left hs]
    exact firstGap_actual_measure (sourceLift W g n hs X).group (hG g n hs X)
      (Q.lowCounting g n hs X) (actual_source_cusp_not_compact W g n hs X hn)
  have hN : sourcePositiveCount W hG Q g n (1/4-a) X ≠ 0 := by
    intro hz
    rw [sourcePositiveCount_of_stable W hG Q g n hs (1/4-a) X,
      ← sourceActualPoint_of_stable W hG Q g n hs X] at hz
    have hG' := (WP.V5.Stage1.ModelGap.firstGap_gt_iff_prefix_void (sourceActualPoint W hG Q g n X) _ ht).2 hz
    rw [hGap] at hG'
    dsimp only [D] at hDa
    linarith only [hG',hDa]
  have hNle : sourcePositiveCount W hG Q g n (1/4-a) X ≤ (huangPositiveCount S X (1/4-a):ENNReal) := by
    rw [sourcePositiveCount_of_stable W hG Q g n hs (1/4-a) X]
    exact actual_low_measure_le_huang_count A B W hG S R g n hs X _ ht
  have hCount : huangPositiveCount S X (1/4-a) ≠ 0 := by
    intro hz
    exact hN (le_antisymm (by simpa only [hz,Nat.cast_zero] using hNle) bot_le)
  let K := R.finite_below g n X (1/4-a) ht
  have hK : huangPositiveCount S X (1/4-a) = K.toFinset.card := by
    simp only [huangPositiveCount,Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ K]
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hK ▸ hCount))
  obtain ⟨ell,he,hE⟩ := K.mem_toFinset.mp hj
  have hA : a ≤ physicalSpectralDeficit S X j := by
    unfold physicalSpectralDeficit
    rw [he,Option.getD_some]
    exact (show a ≤ 1/4-ell by linarith only [hE]).trans (le_max_right _ _)
  let I := (physicalSpectralDeficit_finite_ge S R X (b/2) (by positivity)).toFinset
  have hU : C = ∑ k ∈ I, f (physicalSpectralDeficit S X k) :=
    physicalSpectralStatistic_eq_finset S R X (b/2) (by positivity) f (fun d hd => by
      dsimp only [f]
      rw [hχ.2.2.1 _ ((div_le_iff₀ hb).mpr (by linarith only [hd])),mul_zero])
  have hjI : j ∈ I := (Finite.mem_toFinset _).mpr ((show b/2 ≤ a by linarith only [hb,hba]).trans hA)
  have hf : f (physicalSpectralDeficit S X j) = physicalSpectralDeficit S X j := by
    dsimp only [f]
    rw [hχ.2.2.2 _ ((le_div_iff₀ hb).mpr (by simpa only [one_mul] using hba.le.trans hA)),mul_one]
  exact hCa.not_ge (hA.trans (hf ▸ (Finset.single_le_sum (fun k _ => hF₀ k) hjI).trans_eq hU.symm))

/-- Original upper direction of (16.9), with the sharp logarithmic
coefficient and a genus-uniform error of order c squared. -/
theorem actual_source_linear_gap_moment_upper {P : PsiTheory}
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
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ g in atTop,
      (∫ X,1/4-sourceActualGap W hG g (n g) X ∂wpProbability G g (n g)) ≤
        edgeIntensityConstant*(cuspScale g (n g))^2*log (1/(cuspScale g (n g))^2)+K*(cuspScale g (n g))^2 := by
  obtain ⟨ρ,C,hρ,hC,h⟩ := actual_source_physical_positive_moment_cutoff_mean_uniform G H A B W D S R b
    FS BG J PC n hc hPos hLog χ hχ 1 (by norm_num)
  obtain ⟨K,b₀,hK,hb₀,hModel⟩ := edge_truncated_model_mean_proved χ hχ
  let c g := cuspScale g (n g)
  let κ := edgeIntensityConstant
  have hκ : 0 < κ := by dsimp only [κ,edgeIntensityConstant]; positivity
  obtain ⟨η,hη,hηEq⟩ := inverse_scale_power_subpower c hPos hLog C hC 2
  have hc₂ : Tendsto (fun g => (c g)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using hc.pow 2
  refine ⟨K*κ+2,by positivity,?_⟩
  filter_upwards [h,hPos,hηEq,hη.eventually (gt_mem_nhds hρ),eventually_ge_atTop (3:ℕ),
    actual_scaled_gap_bounded_measurable hG Q n hPos,hc₂.eventually (gt_mem_nhds hb₀),
    hc₂.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))]
    with g hg hcg hηg hη' hg₃ hYdata hCb hC₄
  let v := (c g)^2
  have hv : 0 < v := sq_pos_of_pos hcg
  let μ := wpProbability G g (n g)
  let Xty := G.Moduli g (n g) (fun _=>0)
  let D₀ (X : Xty) := 1/4-sourceActualGap W hG g (n g) X
  let E (X : Xty) := physicalSpectralStatistic S X (fun d => d*χ (d/v))
  let F := ∫ y in Ioi (0:ℝ),edgeProfile y*χ (edgeProfile y/v)
  let α := ((n g:ℝ)*(n g-1)/g)
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  let : IsProbabilityMeasure μ := wpProbability_isProbabilityMeasure G g (n g) hs (Q.uniformRegularity.1 g (n g) hs)
  have hn : 0 < n g := by
    by_contra! hz
    have he : n g = 0 := by omega
    simp only [cuspScale,he,Nat.cast_zero,zero_div,lt_irrefl] at hcg
  have hng : 1 ≤ (n g:ℝ) := by exact_mod_cast hn
  have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
  have hg₀ := zero_lt_one.trans_le hg₁
  have hα₀ : 0 ≤ α := div_nonneg (mul_nonneg (zero_le_one.trans hng) (sub_nonneg.mpr hng)) hg₀.le
  have hα : α ≤ v := by
    dsimp only [α,v,c,cuspScale]
    rw [div_pow,sq_sqrt hg₀.le]
    exact div_le_div_of_nonneg_right (by nlinarith only [hng]) hg₀.le
  obtain ⟨hY,hYB⟩ := hYdata
  have hDMeas : Measurable D₀ := by
    have he : D₀ = fun X => (D₀ X/v)*v := funext fun _ => (div_mul_cancel₀ _ hv.ne').symm
    rw [he]
    exact hY.mul_const _
  have hDI : Integrable D₀ μ := by
    apply Integrable.of_bound hDMeas.aestronglyMeasurable (1/4)
    exact Eventually.of_forall fun X => by
      obtain ⟨h₁,h₂⟩ := hYB X
      have hD₀ : 0 ≤ D₀ X := by simpa only [zero_mul] using (le_div_iff₀ hv).mp h₁
      rw [Real.norm_eq_abs,abs_of_nonneg hD₀]
      exact (div_le_div_iff_of_pos_right hv).mp h₂
  obtain ⟨hEI,hMean⟩ := hg v ⟨le_rfl,hC₄.le⟩
  have hEI' : Integrable E μ := by simpa only [E,rpow_one] using hEI
  have hUpper : (∫ X,E X ∂μ) ≤ α*κ*F+C*(g:ℝ)^(-ρ) := by
    have h' := (le_abs_self _).trans hMean
    simp only [rpow_one] at h'
    dsimp only [E,α,κ,F,μ]
    linarith only [h']
  have hPoint := source_gap_le_physical_linear_moment_cutoff A B W hG Q S R g (n g) hs hn
  have hI := integral_mono hDI ((integrable_const v).add hEI') (fun X => hPoint X χ hχ v hv)
  change (∫ X,D₀ X ∂μ) ≤ ∫ X,v+E X ∂μ at hI
  rw [integral_add (f := fun _ : Xty => v) (g := E) (integrable_const v) hEI',
    integral_const,probReal_univ,smul_eq_mul,one_mul] at hI
  have hFm : F ≤ log (1/v)+K := by
    have he := (abs_le.mp (hModel v hv hCb.le)).2
    rw [integral_Ici_eq_integral_Ioi] at he
    dsimp only [F]
    linarith only [he]
  have hLog₀ : 0 ≤ log (1/v) := log_nonneg ((one_le_div hv).mpr (hC₄.le.trans (by norm_num)))
  have hF' : α*κ*F ≤ v*κ*(log (1/v)+K) :=
    (mul_le_mul_of_nonneg_left hFm (mul_nonneg hα₀ hκ.le)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα hκ.le) (by positivity))
  have hErr : C*(g:ℝ)^(-ρ) ≤ v := by
    have he : C*(1/(c g)^2) = (g:ℝ)^(η g) := by
      simpa only [zpow_neg,zpow_natCast,one_div] using hηg
    apply (div_le_one hv).mp
    calc
      _ = (C*(1/(c g)^2))*(g:ℝ)^(-ρ) := by dsimp only [v]; ring
      _ = (g:ℝ)^(η g-ρ) := by rw [he,rpow_sub hg₀,div_eq_mul_inv,rpow_neg hg₀.le]
      _ ≤ _ := by simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hg₁ (show η g-ρ ≤ 0 by linarith)
  change (∫ X,D₀ X ∂μ) ≤ κ*v*log (1/v)+(K*κ+2)*v
  calc
    _ ≤ v+(α*κ*F+C*(g:ℝ)^(-ρ)) := hI.trans (add_le_add_right hUpper v)
    _ ≤ v+(v*κ*(log (1/v)+K)+v) := by gcongr
    _ = _ := by ring

end WP.V5.Spectral.ActualMeanCorrection
