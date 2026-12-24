import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.SignedFixedPhysicalTrace

/-! Integrate the exact scalar cutoff identity on a measurable spectrum,
with an integrable envelope at the smallest threshold. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ActualMeanCorrection

open WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeScalarProof
open Set MeasureTheory Filter Real

theorem physical_moment_mean_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (D : Ω → ℕ → ℝ)
    (hD : ∀ j, Measurable (fun X => D X j))
    (hDB : ∀ X j, 0 ≤ D X j ∧ D X j ≤ 1/4)
    (hFin : ∀ X d, 0 < d → {j | d ≤ D X j}.Finite)
    (χ : ℝ → ℝ) (hχ : IsMomentCutoff χ) (p b : ℝ) (hb : 0 < b) (hb₄ : b ≤ 1/4)
    (L : ℝ) (hL : 0 < L) (hBound : ∀ x, |momentCutoffDerivative χ p x| ≤ L)
    (hI : Integrable (fun X => ∑' j, physicalTraceEnvelope (D X j/b)) μ) :
    let E (t : ℝ) := ∫ X, ∑' j, momentCutoffDerivative χ p (D X j/t) ∂μ
    let M (X : Ω) := ∑' j, (D X j)^p * χ (D X j/b)
    Integrable M μ ∧ IntegrableOn (fun t => t^(p-1)*E t) (Ioc b (1/2:ℝ)) ∧
      (∫ X,M X ∂μ) = ∫ t in Ioc b (1/2:ℝ), t^(p-1)*E t := by
  classical
  let φ := momentCutoffDerivative χ p
  let M (X : Ω) := ∑' j, (D X j)^p * χ (D X j/b)
  let s := Ioc b (1/2:ℝ)
  let ν := (volume : Measure ℝ).restrict s
  let F (X : Ω) (t : ℝ) := t^(p-1)*(∑' j, φ (D X j/t))
  let E (X : Ω) := ∑' j, physicalTraceEnvelope (D X j/b)
  let I (X : Ω) := (hFin X (b/4) (by positivity)).toFinset
  have hb₂ : b ≤ 1/2 := hb₄.trans (by norm_num)
  let : IsFiniteMeasure ν := ⟨(Measure.restrict_apply_univ (μ:=volume) s ▸
    (measure_mono Ioc_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top (μ:=volume)))⟩
  have hφC := (moment_cutoff_derivative_smooth χ hχ p).continuous
  have hW : ContinuousOn (fun t : ℝ => t^(p-1)) (Icc b (1/2:ℝ)) :=
    continuousOn_id.rpow_const (fun t ht => Or.inl (hb.trans_le ht.1).ne')
  obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn hW).bddAbove
  let K₀ := max 0 K
  have hMsg : Measurable (Function.uncurry F) := by
    have hDprod (j : ℕ) : Measurable (fun z : Ω × ℝ => φ (D z.1 j / z.2)) :=
      hφC.measurable.comp (((hD j).comp measurable_fst).div measurable_snd)
    exact (measurable_snd.pow_const (p-1)).mul (Measurable.tsum hDprod)
  have hI₀ : Integrable (fun z : Ω × ℝ => K₀*(2*L)*E z.1) (μ.prod ν) :=
    ((hI.const_mul (K₀*(2*L))).comp_fst ν)
  have hIn (X : Ω) (j : ℕ) (hj : j ∉ I X) : D X j < b/4 :=
    lt_of_not_ge (fun h => hj ((Finite.mem_toFinset _).mpr h))
  have hZero (X : Ω) (j : ℕ) (hj : j ∉ I X) (t : ℝ) (ht : b ≤ t) :
      φ (D X j/t) = 0 := by
    apply moment_cutoff_derivative_eq_zero_of_lt χ hχ p
    apply (div_lt_iff₀ (hb.trans_le ht)).mpr
    linarith only [hIn X j hj,ht,hb]
  have hE (X : Ω) : E X = ∑ j ∈ I X, physicalTraceEnvelope (D X j/b) := by
    apply tsum_eq_sum
    intro j hj
    exact physicalTraceEnvelope_zero _ ((div_le_iff₀ hb).mpr (by linarith only [hIn X j hj]))
  have hF (X : Ω) (t : ℝ) (ht : b ≤ t) : F X t = t^(p-1)*∑ j ∈ I X, φ (D X j/t) := by
    dsimp only [F]
    rw [tsum_eq_sum (s:=I X) (fun j hj => hZero X j hj t ht)]
  have hPoint (X : Ω) (t : ℝ) (ht : t ∈ s) : ‖F X t‖ ≤ K₀*(2*L)*E X := by
    have ht' := hb.trans ht.1
    rw [hF X t ht.1.le,Real.norm_eq_abs,abs_mul,abs_of_nonneg (rpow_nonneg ht'.le _),hE]
    have htK : t^(p-1) ≤ K₀ := (hK ⟨t,⟨ht.1.le,ht.2⟩,rfl⟩).trans (le_max_right _ _)
    have hLocal (j : ℕ) : |φ (D X j/t)| ≤ (2*L)*physicalTraceEnvelope (D X j/b) := by
      by_cases h : D X j/t < 1/2
      · rw [show φ (D X j/t) = 0 from moment_cutoff_derivative_eq_zero_of_lt χ hχ p _ h,abs_zero]
        exact mul_nonneg (by positivity) (physicalTraceEnvelope_bounds _).1
      · have he := (le_div_iff₀ ht').mp (le_of_not_gt h)
        rw [physicalTraceEnvelope_one_half _ ((le_div_iff₀ hb).mpr (by linarith only [he,ht.1]))]
        exact (hBound _).trans_eq (by ring)
    calc
      _ ≤ t^(p-1)*(∑ j ∈ I X, |φ (D X j/t)|) :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (rpow_nonneg ht'.le _)
      _ ≤ K₀*(∑ j ∈ I X,(2*L)*physicalTraceEnvelope (D X j/b)) :=
        mul_le_mul htK (Finset.sum_le_sum (fun j _ => hLocal j)) (by positivity) (le_max_left _ _)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hJoint : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine hI₀.mono' hMsg.aestronglyMeasurable ?_
    have hMem : ∀ᵐ z : Ω × ℝ ∂μ.prod ν, z.2 ∈ s :=
      (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hMem] with z hz
    exact hPoint z.1 z.2 hz
  have hIdent (X : Ω) : M X = ∫ t,F X t ∂ν := by
    have hSup (j : ℕ) (hj : j ∉ I X) : (D X j)^p * χ (D X j/b) = 0 := by
      rw [hχ.2.2.1 _ ((div_le_iff₀ hb).mpr (by linarith only [hIn X j hj,hb])),mul_zero]
    have hI (j : ℕ) : Integrable (fun t => t^(p-1)*φ (D X j/t)) ν := by
      have hQ : ContinuousOn (fun t : ℝ => D X j/t) (Icc b (1/2:ℝ)) :=
        continuousOn_const.div continuousOn_id (fun _ ht => (hb.trans_le ht.1).ne')
      exact (hW.mul (hφC.comp_continuousOn hQ)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hFae : F X =ᵐ[ν] fun t => ∑ j ∈ I X,t^(p-1)*φ (D X j/t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [hF X t ht.1.le,Finset.mul_sum]
    rw [integral_congr_ae hFae,integral_finsetSum (I X) (fun j _ => hI j)]
    dsimp only [M]
    rw [tsum_eq_sum hSup]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hd : 0 < D X j
    · exact physical_moment_cutoff_eq_integral χ hχ p (D X j) b hd (hDB X j).2 hb hb₄
    · have h₀ : D X j = 0 := le_antisymm (le_of_not_gt hd) (hDB X j).1
      simp only [φ,h₀,zero_div,hχ.2.2.1 0 (by norm_num),mul_zero,
        moment_cutoff_derivative_eq_zero_of_lt χ hχ p 0 (by norm_num),integral_zero]
  have hInner (t : ℝ) :
      (∫ X,F X t ∂μ) = t^(p-1)*(∫ X,∑' j,φ (D X j/t) ∂μ) := by
    dsimp only [F]
    rw [integral_const_mul]
  refine ⟨hJoint.integral_prod_left.congr (Eventually.of_forall fun X => (hIdent X).symm),
    hJoint.integral_prod_right.congr (Eventually.of_forall hInner),?_⟩
  change (∫ X,M X ∂μ) = _
  simp_rw [hIdent]
  rw [integral_integral_swap hJoint]
  simp_rw [F,integral_const_mul]
  rfl

end WP.V5.Spectral.ActualMeanCorrection
