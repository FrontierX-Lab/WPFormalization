import Papers.WP.Proof.Spectral.Hecke.Scalar.WaistLeadingLimit
import Papers.WP.Proof.Spectral.Hecke.Profile.EdgeProfileBasics

/-! Actual superlevel lengths of the literal Hecke profile. Neither a chosen
inverse nor an inverse asymptotic is a premise. Source:14m lines20–48 and
appQa lines232–241. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeTailMomentProof
open Set Filter Real MeasureTheory
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeProfileProof
open WP.V5.Spectral.HeckeScalarProof
open scoped Topology ENNReal

lemma actual_edge_profile_leading_limit :
    Tendsto (fun y : ℝ => y * edgeProfile y) atTop (𝓝 1) := by
  have hc : Tendsto (fun y : ℝ => sqrt (4 + y)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have hq := actual_deficit_leading_limit.comp hc
  have hq' : Tendsto (fun y : ℝ => (4 + y) * edgeProfile y) atTop (𝓝 1) := by
    apply hq.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    dsimp only [Function.comp_apply]
    rw [sq_sqrt (by linarith : 0 ≤ 4 + y)]
    rfl
  have hz := edgeProfile_tendsto_zero.const_mul 4
  convert hq'.sub hz using 1
  · funext y
    ring
  · norm_num

lemma actual_edge_threshold_interval (t : ℝ) (ht : 0 < t) (htq : t < 1/4) :
    ∃ y : ℝ, 0 < y ∧ edgeProfile y = t ∧
      {x : ℝ | 0 ≤ x ∧ t ≤ edgeProfile x} = Icc 0 y := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp edgeProfile_tendsto_zero).2 t ht)
  let A := max N 1
  have hA : 0 < A := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_right _ _)
  have hAT : edgeProfile A < t := hN A (le_max_left _ _)
  have hcont : ContinuousOn edgeProfile (Icc 0 A) :=
    edgeProfile_continuousOn.mono Icc_subset_Ici_self
  have hRange : t ∈ Icc (edgeProfile A) (edgeProfile 0) :=
    ⟨hAT.le, by rw [edgeProfile_at_zero]; exact htq.le⟩
  obtain ⟨y,hy,hEq⟩ := intermediate_value_Icc' hA.le hcont hRange
  have hyp : 0 < y := by
    by_contra! hh
    have hz : y = 0 := le_antisymm hh hy.1
    rw [hz,edgeProfile_at_zero] at hEq
    linarith
  refine ⟨y,hyp,hEq,?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨hx.1,?_⟩
    by_contra! hyx
    have he := edgeProfile_strictAntiOn hyp.le hx.1 hyx
    rw [hEq] at he
    exact (not_lt_of_ge hx.2) he
  · intro hx
    refine ⟨hx.1,?_⟩
    have he := edgeProfile_strictAntiOn.antitoneOn hx.1 hyp.le hx.2
    simpa only [hEq] using he

lemma actual_edge_tail_exact (t : ℝ) (ht : 0 < t) (htq : t < 1/4) :
    0 < edgeProfileTailLength t ∧
      edgeProfile (edgeProfileTailLength t) = t ∧
      edgeProfileTailMeasure t = ENNReal.ofReal (edgeProfileTailLength t) ∧
      {y : ℝ | 0 ≤ y ∧ t ≤ edgeProfile y} = Icc 0 (edgeProfileTailLength t) := by
  obtain ⟨y,hy,hEq,hSet⟩ := actual_edge_threshold_interval t ht htq
  have hM : edgeProfileTailMeasure t = ENNReal.ofReal y := by
    unfold edgeProfileTailMeasure
    rw [hSet,Real.volume_Icc,sub_zero]
  have hH : edgeProfileTailLength t = y := by
    unfold edgeProfileTailLength
    rw [hM,ENNReal.toReal_ofReal hy.le]
  rw [hH]
  exact ⟨hy,hEq,hM,hSet⟩

lemma actual_edge_tail_tendsto_atTop :
    Tendsto edgeProfileTailLength (𝓝[>] (0 : ℝ)) atTop := by
  have hSmall : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hDomain : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/4 :=
    (tendsto_order.mp hSmall).2 _ (by norm_num)
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  apply tendsto_atTop.2
  intro M
  have hAtM : ∀ᶠ t : ℝ in 𝓝[>] 0, t < edgeProfile (max M 0) :=
    (tendsto_order.mp hSmall).2 _ (edgeProfile_bounds _ (le_max_right M 0)).1
  filter_upwards [htpos,hDomain,hAtM] with t ht hd hm
  have hExact := actual_edge_tail_exact t ht hd
  by_contra! hHM
  have he := edgeProfile_strictAntiOn.antitoneOn hExact.1.le (le_max_right M 0)
    (hHM.le.trans (le_max_left M 0))
  rw [hExact.2.1] at he
  linarith

theorem actual_edge_tail_inverse_limit :
    Tendsto (fun b : ℝ => b * edgeProfileTailLength b) (𝓝[>] 0) (𝓝 1) := by
  have h := actual_edge_profile_leading_limit.comp actual_edge_tail_tendsto_atTop
  apply h.congr'
  have hbpos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  have hSmall : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [hbpos,(tendsto_order.mp hSmall).2 (1/4) (by norm_num)] with b hb hq
  dsimp only [Function.comp_apply]
  rw [(actual_edge_tail_exact b hb hq).2.1,mul_comm]

theorem actual_edge_tail_inverse :
    Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ)) edgeProfileTailLength
      (fun b : ℝ => 1 / b) := by
  apply Asymptotics.isEquivalent_iff_tendsto_one ?_ |>.mpr
  · change Tendsto (fun b : ℝ => edgeProfileTailLength b / (1 / b)) (𝓝[>] 0) (𝓝 1)
    simpa only [one_div,div_eq_mul_inv,mul_one,inv_inv,mul_comm] using actual_edge_tail_inverse_limit
  · filter_upwards [show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin] with b hb
    exact one_div_ne_zero hb.ne'

end WP.V5.Spectral.HeckeTailMomentProof
