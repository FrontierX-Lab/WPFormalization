import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeTailMoments
import Papers.WP.Proof.Critical.PantsTrimming.Count
import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.EnergyCount

/-! The first moment of the full original moving model count. -/
noncomputable section
set_option autoImplicit false
universe u v w z

namespace WP.V5.Critical.DisjointPants

open Set Filter MeasureTheory Asymptotics WP.External
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeScalarProof
open WP.V5.Task2.CriticalMoving.Next WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.PantsTrimming
open scoped _root_.Topology ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- The literal model energy superlevel uses the closed physical cutoff. -/
theorem moving_edge_model_energy_iff_cutoff (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (ht : a*c^2 < 1/4) (s : ℝ) (hs : 0 ≤ s) :
    modelEnergy s ≤ 1/4-a*c^2 ↔ s ≤ edgeWaistCutoff a c := by
  rw [modelEnergy_eq_quarter_sub_waistProfile]
  have h := Set.ext_iff.mp (moving_edge_model_superlevel_Icc a c ha hc ht) s
  change (0 ≤ s ∧ a ≤ waistProfile s/c^2) ↔
    (0 ≤ s ∧ s ≤ edgeWaistCutoff a c) at h
  rw [and_iff_right hs, and_iff_right hs, le_div_iff₀ (sq_pos_of_pos hc)] at h
  exact (sub_le_sub_iff_left (1/4:ℝ)).trans h

/-- The full one-marked moving count uses the same closed event on
model energies and the same physical cutoff as the Campbell integral. -/
theorem moving_edge_one_window_eq_model_count {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (ht : a*c^2 < 1/4) :
    windowCount T X (edgeWaistCutoff a c) (fun _ : Fin 1 => Icc 0 (edgeWaistCutoff a c)) =
      pantsEnergyCount H X (1/4-a*c^2) := by
  rw [pantsEnergyCount_eq_prefix H X _ _ (moving_edge_model_energy_iff_cutoff a c ha hc ht),
    ←windowCount_one_eq_pantsCount T]
  unfold windowCount
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro γ
  apply forall_congr'
  intro i
  change (0 ≤ H.length (γ.val.val i) ∧ _) ↔ (0 < H.length (γ.val.val i) ∧ _)
  rw [and_iff_right (H.length_pos _).le, and_iff_right (H.length_pos _)]

/-- The WP mean of the full original \(Z_g(a)\) tends to \(κ₀/a\).
There is one mark, so no geometric separation condition enters this mean. -/
theorem moving_edge_full_model_mean (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hpos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hlog : (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ)))
    (a : ℝ) (ha : 0 < a) :
    Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      (pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2) : ℝ≥0∞) ∂wpProbability G g (n g))
      atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a))) := by
  have hcR := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (fun g => cuspScale g (n g)) hc hpos
  have hSmall := ((waist_threshold_scale_tendsto a).comp hcR).eventually
    (eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num))
  have h := moving_edge_ordered_disjoint_tail_moments T MI n hc hpos hlog 1 a ha
    (fun _ => a) (fun _ => le_rfl)
  rw [Fin.prod_univ_one] at h
  apply h.congr'
  filter_upwards [hpos,hSmall] with g hg ht
  simp_rw [moving_edge_one_window_eq_model_count T _ ha hg ht]

/-- The same count has its ordinary real WP mean at the limiting intensity. -/
theorem moving_edge_full_model_real_mean (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hpos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hlog : (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ)))
    (a : ℝ) (ha : 0 < a) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      (pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2) : ℝ) ∂wpProbability G g (n g))
      atTop (𝓝 (edgeIntensityConstant/a)) := by
  let c g := cuspScale g (n g)
  have hκ : 0 ≤ edgeIntensityConstant/a := by unfold edgeIntensityConstant; positivity
  have hcR := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c hc hpos
  have hSmall := ((waist_threshold_scale_tendsto a).comp hcR).eventually
    (eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num))
  have h := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp
    (moving_edge_full_model_mean T MI n hc hpos hlog a ha)
  rw [ENNReal.toReal_ofReal hκ] at h
  apply h.congr'
  filter_upwards [hpos,hSmall] with g hg ht
  let b := 1/4-a*(c g)^2
  have hb : 0 < b := sub_pos.mpr ht
  have hb₄ : b < 1/4 := sub_lt_self _ (mul_pos ha (sq_pos_of_pos hg))
  have hm : Measurable (fun X : G.Moduli g (n g) (fun _ => 0) =>
      (pantsEnergyCount H X b : ℝ≥0∞)) :=
    Measurable.of_discrete.comp (pantsEnergyCount_measurable H b hb hb₄)
  simpa only [Function.comp_def, ENNReal.toReal_natCast] using
    (integral_toReal (μ := wpProbability G g (n g)) hm.aemeasurable
      (Eventually.of_forall fun X => ENNReal.natCast_lt_top (pantsEnergyCount H X b))).symm

/-- The actual full model counts at a fixed positive moving threshold are
tight with the eventual first-moment bound needed for min--max in (K.18). -/
theorem moving_edge_full_model_count_tail (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hpos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hlog : (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ)))
    (a : ℝ) (ha : 0 < a) :
    ∀ᶠ g : ℕ in atTop, ∀ K : ℕ, 0 < K →
      wpProbability G g (n g) {X | K ≤ pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2)} ≤
        ENNReal.ofReal (edgeIntensityConstant/a+1)/K := by
  let c g := cuspScale g (n g)
  have hκ : 0 ≤ edgeIntensityConstant/a := by unfold edgeIntensityConstant; positivity
  have hcR := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c hc hpos
  have hSmall := ((waist_threshold_scale_tendsto a).comp hcR).eventually
    (eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num))
  have hUpper : ENNReal.ofReal (edgeIntensityConstant/a) <
      ENNReal.ofReal (edgeIntensityConstant/a+1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (lt_add_one _)
  have hMean := (moving_edge_full_model_mean T MI n hc hpos hlog a ha).eventually (eventually_lt_nhds hUpper)
  filter_upwards [hpos,hSmall,hMean] with g hg ht hM
  intro K hK
  let b := 1/4-a*(c g)^2
  have hb : 0 < b := sub_pos.mpr ht
  have hb₄ : b < 1/4 := sub_lt_self _ (mul_pos ha (sq_pos_of_pos hg))
  have hm : Measurable (fun X : G.Moduli g (n g) (fun _ => 0) =>
      (pantsEnergyCount H X b : ℝ≥0∞)) :=
    Measurable.of_discrete.comp (pantsEnergyCount_measurable H b hb hb₄)
  have hmarkov := meas_ge_le_lintegral_div (μ := wpProbability G g (n g)) hm.aemeasurable
    (show (K : ℝ≥0∞) ≠ 0 by positivity) (ENNReal.natCast_ne_top K)
  have hset :
      {X : G.Moduli g (n g) (fun _ => 0) | K ≤ pantsEnergyCount H X b} =
      {X : G.Moduli g (n g) (fun _ => 0) | (K : ℝ≥0∞) ≤ (pantsEnergyCount H X b : ℝ≥0∞)} := by
    ext X
    simp
  change wpProbability G g (n g) {X | K ≤ pantsEnergyCount H X b} ≤ _
  rw [hset]
  exact hmarkov.trans (ENNReal.div_le_div_right hM.le _)

/-- The original moving model counts have finite first moment for all
sufficiently large genera, without isolation or a moment of order two. -/
theorem moving_edge_full_model_count_eventually_integrable (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hpos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hlog : (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ)))
    (a : ℝ) (ha : 0 < a) :
    ∀ᶠ g : ℕ in atTop, Integrable (fun X : G.Moduli g (n g) (fun _ => 0) =>
      (pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2) : ℝ)) (wpProbability G g (n g)) := by
  let c g := cuspScale g (n g)
  have hcR := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c hc hpos
  have hSmall := ((waist_threshold_scale_tendsto a).comp hcR).eventually
    (eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num))
  have hFinite := (moving_edge_full_model_mean T MI n hc hpos hlog a ha).eventually
    (eventually_lt_nhds (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top))
  filter_upwards [hpos,hSmall,hFinite] with g hg ht hM
  let b := 1/4-a*(c g)^2
  have hb : 0 < b := sub_pos.mpr ht
  have hb₄ : b < 1/4 := sub_lt_self _ (mul_pos ha (sq_pos_of_pos hg))
  have hm : Measurable (fun X : G.Moduli g (n g) (fun _ => 0) =>
      (pantsEnergyCount H X b : ℝ≥0∞)) :=
    Measurable.of_discrete.comp (pantsEnergyCount_measurable H b hb hb₄)
  simpa only [ENNReal.toReal_natCast] using integrable_toReal_of_lintegral_ne_top hm.aemeasurable hM.ne

/-- The expected number in the model threshold strip used in (K.19).
Both endpoints come from the full physical count on the same WP surface. -/
theorem moving_edge_model_threshold_strip_mean (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hpos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hlog : (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ)))
    (a η : ℝ) (ha : 0 < a) (hη : 0 < η) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      (pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2) : ℝ) -
      (pantsEnergyCount H X (1/4-(a+η)*(cuspScale g (n g))^2) : ℝ) ∂wpProbability G g (n g))
      atTop (𝓝 (edgeIntensityConstant/a - edgeIntensityConstant/(a+η))) := by
  have h := (moving_edge_full_model_real_mean T MI n hc hpos hlog a ha).sub
    (moving_edge_full_model_real_mean T MI n hc hpos hlog (a+η) (add_pos ha hη))
  apply h.congr'
  filter_upwards [moving_edge_full_model_count_eventually_integrable T MI n hc hpos hlog a ha,
    moving_edge_full_model_count_eventually_integrable T MI n hc hpos hlog (a+η) (add_pos ha hη)]
    with g hA hB
  exact (integral_sub hA hB).symm

end WP.V5.Critical.DisjointPants
