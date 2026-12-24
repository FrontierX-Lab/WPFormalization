import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingCountProbability
import Papers.WP.Proof.Spectral.CriticalMatching.ActualMeanLower.MeanBudget

/-! The exact same-source signed expectation step in (K.19). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.External.ShortFillingGeometry
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Critical.DisjointPants
open WP.V5.Stage1.ActualSpectralDeficit WP.V5.Stage1.ActualMeanLower
open scoped ENNReal _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B : SourceBundle A hc₀} {W : ClassicalWPSource B}

private theorem moving_waist_count_mono (H : HyperbolicCurveGeometry.{u,v,w} G)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (s t : ℝ)
    (ht : 0 < t) (ht' : t < 1/4) (hst : s ≤ t) :
    pantsEnergyCount H X s ≤ pantsEnergyCount H X t := by
  let _ := pantsEnergyCount_finite H X t ht ht'
  unfold pantsEnergyCount
  apply Nat.card_le_card_of_injective
    (f := fun γ => ⟨γ.val,γ.property.1.trans hst,γ.property.2⟩)
  intro x y h
  apply Subtype.ext
  exact congrArg (fun u => (u.val : H.Primitive g n X)) h

/-- The positive deficit in (K.19) tends to zero in mean. The two explicit
paper premises are the full-model tail conclusion of (K.12) and the
same-source lower-spectral probability conclusion of (K.18). The full and
buffer model means are the actual Campbell integrals. -/
theorem wp_moving_count_deficit_tendsto_zero
    (T : MulticurveTopology.{u,v,w,uT} G H) (MI : MirzakhaniIntegration G H T)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (a : ℝ) (ha : 0 < a)
    (hModelTail : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ g in atTop,
      (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        let Z := pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2)
        if K < Z then (Z:ℝ≥0∞) else 0 ∂wpProbability G g (n g)) ≤ ENNReal.ofReal ε)
    (hLower : ∀ η > 0, Tendsto (fun g => wpProbability G g (n g) {X |
      (pantsEnergyCount H X (1/4-(a+η)*(cuspScale g (n g))^2):ℝ≥0∞) ≤
      sourcePositiveCount W hG Q g (n g) (1/4-a*(cuspScale g (n g))^2) X}) atTop (𝓝 1)) :
    Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      sourceCountDeficit W hG Q g (n g) (1/4-a*(cuspScale g (n g))^2) X
        ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  let c (g : ℕ) := cuspScale g (n g)
  let t (g : ℕ) := 1/4-a*c g^2
  let Z (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := pantsEnergyCount H X (t g)
  let N (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := sourcePositiveCount W hG Q g (n g) (t g) X
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  by_cases hTop : ε = ⊤
  · exact Eventually.of_forall (fun _ => hTop ▸ le_top)
  let δ : ℝ := ε.toReal/3
  have hδ : 0 < δ := div_pos (ENNReal.toReal_pos hε.ne' hTop) (by norm_num)
  have hδReal : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  obtain ⟨K,hTail⟩ := hModelTail δ hδ
  have hμCont : ContinuousAt (fun η : ℝ => edgeIntensityConstant/a - edgeIntensityConstant/(a+η)) 0 := by
    apply continuousAt_const.sub
    exact continuousAt_const.div (by fun_prop) (by simpa using ha.ne')
  have hμNear : Tendsto (fun η : ℝ => edgeIntensityConstant/a - edgeIntensityConstant/(a+η))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero,sub_self] using hμCont.tendsto.mono_left nhdsWithin_le_nhds
  have hηpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η,hη,hμ⟩ := (hηpos.and (hμNear.eventually (gt_mem_nhds hδ))).exists
  let b (g : ℕ) := 1/4-(a+η)*c g^2
  let Zb (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := pantsEnergyCount H X (b g)
  let Bad (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) := {X | ¬(Zb g X:ℝ≥0∞) ≤ N g X}
  have hδa : 0 < a+η := add_pos ha hη
  have hSmall := (hc.pow 2).const_mul (a+η)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hSmall
  have hThreshold : ∀ᶠ g in atTop, 0 < b g ∧ b g ≤ t g ∧ t g < 1/4 := by
    filter_upwards [hPos,hSmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with g hPos hSmall
    have hPos2 := sq_pos_of_pos hPos
    refine ⟨sub_pos.mpr hSmall,?_,sub_lt_self _ (mul_pos ha hPos2)⟩
    dsimp only [b,t,c]
    nlinarith only [mul_nonneg hη.le hPos2.le]
  have hUpperBad : Tendsto (fun g => wpProbability G g (n g) (Bad g)) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_sub_left (a:=(1:ℝ≥0∞)) (by simp)).tendsto 1 |>.comp (hLower η hη)
    rw [tsub_self] at h
    apply h.congr'
    filter_upwards [hThreshold,eventually_ge_atTop (2:ℕ)] with g hg hg₂
    have hStable : WP.Stable g (n g) := by unfold WP.Stable; omega
    let _ := wpProbability_isProbabilityMeasure G g (n g) hStable (Q.uniformRegularity.1 g (n g) hStable)
    have hm : MeasurableSet {X : G.Moduli g (n g) (fun _ => 0) | (Zb g X:ℝ≥0∞) ≤ N g X} :=
      measurableSet_le ((measurable_of_countable (fun j:ℕ => (j:ℝ≥0∞))).comp
        (pantsEnergyCount_measurable H (b g) hg.1 (hg.2.1.trans_lt hg.2.2)))
        (sourcePositiveCount_measurable W hG Q g (n g) (t g))
    have hComplement := measure_compl hm (measure_ne_top (wpProbability G g (n g)) _)
    rw [measure_univ] at hComplement
    simpa only [Function.comp_apply,Bad,compl_ofPred] using hComplement.symm
  have hCap : Tendsto (fun g => (K:ℝ≥0∞) * wpProbability G g (n g) (Bad g)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hUpperBad
      (Or.inr (ENNReal.natCast_ne_top K))
  have hBuf := moving_edge_model_threshold_strip_mean T MI n hc hPos hLog a η ha hη
  have hZInt := moving_edge_full_model_count_eventually_integrable T MI n hc hPos hLog a ha
  have hBInt := moving_edge_full_model_count_eventually_integrable T MI n hc hPos hLog (a+η) hδa
  filter_upwards [hThreshold,hTail,hZInt,hBInt,hBuf.eventually (gt_mem_nhds hμ),
    ENNReal.tendsto_nhds_zero.1 hCap _ hδReal] with g hg hTail hZInt hBInt hBuf hCap
  have hmZ := pantsEnergyCount_measurable H (t g) (hg.1.trans_le hg.2.1) hg.2.2 (g:=g) (n:=n g)
  have hmB := pantsEnergyCount_measurable H (b g) hg.1 (hg.2.1.trans_lt hg.2.2) (g:=g) (n:=n g)
  have hmBad : MeasurableSet (Bad g) := by
    apply MeasurableSet.compl
    exact measurableSet_le ((measurable_of_countable (fun j:ℕ => (j:ℝ≥0∞))).comp hmB)
      (sourcePositiveCount_measurable W hG Q g (n g) (t g))
  have hMono (X : G.Moduli g (n g) (fun _ => 0)) : Zb g X ≤ Z g X :=
    moving_waist_count_mono H X (b g) (t g) (hg.1.trans_le hg.2.1) hg.2.2 hg.2.1
  have hNonneg : 0 ≤ᵐ[wpProbability G g (n g)] fun X => (Z g X:ℝ)-(Zb g X:ℝ) :=
    Eventually.of_forall fun X => sub_nonneg.mpr (by exact_mod_cast hMono X)
  have hInc : (∫⁻ X, ((Z g X-Zb g X:ℕ):ℝ≥0∞) ∂wpProbability G g (n g)) ≤ ENNReal.ofReal δ := by
    have he : ENNReal.ofReal (∫ X, (Z g X:ℝ)-(Zb g X:ℝ) ∂wpProbability G g (n g)) =
        ∫⁻ X, ENNReal.ofReal ((Z g X:ℝ)-(Zb g X:ℝ)) ∂wpProbability G g (n g) :=
      ofReal_integral_eq_lintegral_ofReal (hZInt.sub hBInt) hNonneg
    have hp (X : G.Moduli g (n g) (fun _ => 0)) : ENNReal.ofReal ((Z g X:ℝ)-(Zb g X:ℝ)) =
        ((Z g X-Zb g X:ℕ):ℝ≥0∞) := by
      rw [← Nat.cast_sub (hMono X), ENNReal.ofReal_natCast]
    simp only [hp] at he
    rw [← he]
    exact ENNReal.ofReal_le_ofReal hBuf.le
  have hBudget := deficit_lintegral_budget (wpProbability G g (n g)) (Z g) (Zb g) (N g) hmZ hmB hmBad K
  calc
    _ ≤ _ := hBudget
    _ ≤ ENNReal.ofReal δ+(ENNReal.ofReal δ+ENNReal.ofReal δ) := add_le_add hInc (add_le_add hCap hTail)
    _ = ε := by
      rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add hδ.le (add_nonneg hδ.le hδ.le),
        show δ+(δ+δ)=ε.toReal by dsimp only [δ]; ring, ENNReal.ofReal_toReal hTop]

/-- The complete implication (K.19) on the exact paired counts, with the
moving spectral mean (K.5), full-model tails (K.12), and probability lower
bound (K.18) visible as the three paper dependencies. -/
theorem wp_moving_count_L1_of_moving_means_and_lower
    (T : MulticurveTopology.{u,v,w,uT} G H) (MI : MirzakhaniIntegration G H T)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (a : ℝ) (ha : 0 < a)
    (hModelTail : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ g in atTop,
      (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        let Z := pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2)
        if K < Z then (Z:ℝ≥0∞) else 0 ∂wpProbability G g (n g)) ≤ ENNReal.ofReal ε)
    (hLower : ∀ η > 0, Tendsto (fun g => wpProbability G g (n g) {X |
      (pantsEnergyCount H X (1/4-(a+η)*(cuspScale g (n g))^2):ℝ≥0∞) ≤
      sourcePositiveCount W hG Q g (n g) (1/4-a*(cuspScale g (n g))^2) X}) atTop (𝓝 1))
    (hMean : Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      sourcePositiveCount W hG Q g (n g) (1/4-a*(cuspScale g (n g))^2) X ∂wpProbability G g (n g))
      atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a)))) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      |(sourcePositiveCount W hG Q g (n g) (1/4-a*(cuspScale g (n g))^2) X).toReal-
        (pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2):ℝ)| ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  let t (g : ℕ) := 1/4-a*(cuspScale g (n g))^2
  let μ (g : ℕ) := wpProbability G g (n g)
  let N (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := sourcePositiveCount W hG Q g (n g) (t g) X
  let Z (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := pantsEnergyCount H X (t g)
  let D (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := sourceCountDeficit W hG Q g (n g) (t g) X
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  have hD := wp_moving_count_deficit_tendsto_zero T MI hG Q n hc hclog a ha hModelTail hLower
  have hLimit₀ : 0 ≤ edgeIntensityConstant/a := by unfold edgeIntensityConstant; positivity
  have hDreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hD
  have hNreal := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hMean
  simp only [ENNReal.toReal_zero] at hDreal
  rw [ENNReal.toReal_ofReal hLimit₀] at hNreal
  have hZmean := moving_edge_full_model_real_mean T MI n hc hPos hLog a ha
  have hZInt := moving_edge_full_model_count_eventually_integrable T MI n hc hPos hLog a ha
  have hNInt : ∀ᶠ g in atTop, Integrable (fun X => (N g X).toReal) (μ g) := by
    filter_upwards [hMean.eventually (gt_mem_nhds (show ENNReal.ofReal (edgeIntensityConstant/a) < ⊤ from
      ENNReal.ofReal_lt_top))] with g h
    exact integrable_toReal_of_lintegral_ne_top (sourcePositiveCount_measurable W hG Q g (n g) (t g)).aemeasurable h.ne
  have hSmall := (hc.pow 2).const_mul a
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hSmall
  have hThreshold : ∀ᶠ g in atTop, 0 < t g ∧ t g < 1/4 := by
    filter_upwards [hPos,hSmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with g hPos hSmall
    exact ⟨sub_pos.mpr hSmall,sub_lt_self _ (mul_pos ha (sq_pos_of_pos hPos))⟩
  have h := (hNreal.sub hZmean).add (hDreal.const_mul 2)
  rw [sub_self,mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [hNInt,hZInt,hThreshold] with g hNInt hZInt hg
  have hNId : (∫ X, (N g X).toReal ∂μ g) = (∫⁻ X, N g X ∂μ g).toReal :=
    integral_toReal (sourcePositiveCount_measurable W hG Q g (n g) (t g)).aemeasurable
      (Eventually.of_forall (fun X => (sourcePositiveCount_ne_top W hG Q g (n g) (t g) X).lt_top))
  have hDId : (∫ X, (D g X).toReal ∂μ g) = (∫⁻ X, D g X ∂μ g).toReal :=
    integral_toReal (sourceCountDeficit_measurable W hG Q g (n g) (t g) hg.1 hg.2).aemeasurable
      (Eventually.of_forall (fun X => (sourceCountDeficit_le_count W hG Q g (n g) (t g) X).trans_lt (ENNReal.natCast_lt_top _)))
  have hs := ActualMeanLower.actual_count_signed_L1_identity W hG Q g (n g) (t g) hNInt hZInt
  rw [hNId,hDId] at hs
  exact hs.symm

end WP.V5.Stage1.LiteralCutTransplant
