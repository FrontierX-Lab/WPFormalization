import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneSnakeProperSource
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneDilation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ScaledFiniteSnakeLaw

/-! Exact scale covariance of the original two-sided Gaussian label
kernel and its joint law with the actual plane lifetime. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WP.V5.Brownian.TangentCoding

private theorem planeLifetimeCovariance_dilation (Λ : ℝ) (hΛ : 0 < Λ) (X : PlaneSnakeHolderLifetime) (s t : ℝ) :
    planeLifetimeCovariance (scaledRadialLifetime Λ X.val) s t =
      Λ ^ 2 * planeLifetimeCovariance X.val (s / Λ ^ 4) (t / Λ ^ 4) := by
  let T := Λ ^ 4
  have hT : 0 < T := pow_pos hΛ 4
  have hH : 0 < Λ ^ 2 := pow_pos hΛ 2
  let S := planeLifetimeInterval (s / T) (t / T)
  have hS : S.Nonempty := planeLifetimeInterval_nonempty _ _
  have hTime : (fun u : ℝ => u * T) '' S = planeLifetimeInterval s t := by
    simpa only [div_mul_cancel₀ _ hT.ne'] using lifetimeInterval_image_dilation T hT (s / T) (t / T)
  have hImage : scaledRadialLifetime Λ X.val '' planeLifetimeInterval s t =
      (fun x : ℝ => Λ ^ 2 * x) '' (X.val '' S) := by
    rw [← hTime, image_image, image_image]
    apply image_congr
    intro w _
    change Λ ^ 2 * X.val ((w * T) / T) = Λ ^ 2 * X.val w
    rw [mul_div_cancel_right₀ _ hT.ne']
  let K := X.val '' S
  have hKbelow : BddBelow K := ⟨0, by rintro _ ⟨u, _, rfl⟩; exact X.property.1 u⟩
  have hScaleBelow : BddBelow ((fun x : ℝ => Λ ^ 2 * x) '' K) :=
    ⟨Λ ^ 2 * sInf K, by
      rintro _ ⟨u, hu, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hKbelow hu) hH.le⟩
  change sInf (scaledRadialLifetime Λ X.val '' planeLifetimeInterval s t) = Λ ^ 2 * sInf K
  rw [hImage]
  refine le_antisymm ?_ (le_csInf ((hS.image X.val).image _) ?_)
  · rw [mul_comm (Λ ^ 2)]
    apply (div_le_iff₀ hH).mp
    apply le_csInf (hS.image X.val)
    intro u hu
    exact (div_le_iff₀ hH).mpr ((csInf_le hScaleBelow ⟨u, hu, rfl⟩).trans_eq (mul_comm _ _))
  · rintro _ ⟨u, hu, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hKbelow hu) hH.le

private theorem holder_scaledPlaneSnakeLifetime (Λ : ℝ) (hΛ : 0 < Λ) (X : PlaneSnakeHolderLifetime)
    (n : ℕ) : ∃ K : ℝ≥0, HolderOnWith K (1 / 8) (scaledRadialLifetime Λ X.val)
      (Icc (-((n : ℝ) + 1)) (n + 1)) := by
  let T := Λ ^ 4
  have hT : 0 < T := pow_pos hΛ 4
  let M := (n : ℝ) + 1
  obtain ⟨m, hm⟩ := exists_nat_ge (M / T)
  obtain ⟨K, hK⟩ := X.property.2.2 m
  let θ (t : ℝ) := t / T
  have hMap : MapsTo θ (Icc (-M) M) (Icc (-((m : ℝ) + 1)) (m + 1)) := by
    intro t ht
    have hM : M / T ≤ (m : ℝ) + 1 := le_trans hm (le_add_of_nonneg_right (by norm_num))
    refine ⟨?_, (div_le_div_of_nonneg_right ht.2 hT.le).trans hM⟩
    have h := div_le_div_of_nonneg_right ht.1 hT.le
    rw [neg_div] at h
    exact (neg_le_neg hM).trans h
  have hLip (c : ℝ) : LipschitzWith ‖c‖₊ (fun t : ℝ => c * t) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp only [Real.dist_eq, ← mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs, le_refl]
  have hClock : LipschitzWith ‖T⁻¹‖₊ θ := by
    simpa only [θ, div_eq_mul_inv, mul_comm] using hLip T⁻¹
  have hComp := hK.comp ((holderWith_one.mpr hClock).holderOnWith (Icc (-M) M)) hMap
  have hScale := (holderWith_one.mpr (hLip (Λ ^ 2))).comp_holderOnWith hComp
  change ∃ K : ℝ≥0, HolderOnWith K (1 / 8) ((fun y : ℝ => Λ ^ 2 * y) ∘ (X.val ∘ θ)) (Icc (-M) M)
  exact ⟨_, by simpa only [one_mul, mul_one] using hScale⟩

/-- The actual lifetime scaling of the transient plane source. -/
def scaledPlaneSnakeLifetime (Λ : ℝ) (hΛ : 0 < Λ) (X : PlaneSnakeTransientLifetime) :
    PlaneSnakeTransientLifetime := by
  let Y := scaledRadialLifetime Λ X.val.val
  have hT := pow_pos hΛ 4
  refine ⟨⟨Y, ?_, ?_, holder_scaledPlaneSnakeLifetime Λ hΛ X.val⟩, ?_, ?_⟩
  · intro t
    exact mul_nonneg (sq_nonneg _) (X.val.property.1 _)
  · change Λ ^ 2 * X.val.val (0 / Λ ^ 4) = 0
    rw [zero_div, X.val.property.2.1, mul_zero]
  · exact (tendsto_const_mul_atTop_of_pos (pow_pos hΛ 2)).mpr
      (X.property.1.comp ((tendsto_div_const_atBot_of_pos hT).mpr tendsto_id))
  · exact (tendsto_const_mul_atTop_of_pos (pow_pos hΛ 2)).mpr
      (X.property.2.comp ((tendsto_div_const_atTop_of_pos hT).mpr tendsto_id))

theorem measurable_scaledPlaneSnakeLifetime (Λ : ℝ) (hΛ : 0 < Λ) :
    Measurable (scaledPlaneSnakeLifetime Λ hΛ) :=
  ((measurable_scaledRadialLifetime Λ).comp (measurable_subtype_coe.comp measurable_subtype_coe)).subtype_mk.subtype_mk

/-- The same two-tail Gaussian labels transform with label amplitude `Λ`
and time length `Λ ^ 4` at every actual transient lifetime. -/
theorem planeSnakeLabelKernel_dilation (Λ : ℝ) (hΛ : 0 < Λ) (X : PlaneSnakeTransientLifetime) :
    (planeSnakeLabelKernel X.val).map (scaledFiniteSnakeLabels Λ) =
      planeSnakeLabelKernel (scaledPlaneSnakeLifetime Λ hΛ X).val := by
  let Y := scaledPlaneSnakeLifetime Λ hΛ X
  let μ := planeSnakeLabelKernel X.val
  let ν := planeSnakeLabelKernel Y.val
  obtain ⟨hGμ, hMeanμ, hCovμ⟩ := planeSnakeLabelKernel_moments X.val
  obtain ⟨hGν, hMeanν, hCovν⟩ := planeSnakeLabelKernel_moments Y.val
  refine (gaussian_continuous_readout_law_eq μ ν (scaledFiniteSnakeLabels Λ) id
    (measurable_scaledFiniteSnakeLabels Λ) measurable_id ?_ hGν ?_ ?_).trans Measure.map_id
  · exact ((hGμ.comp_right (fun t => t / Λ ^ 4)).smul (fun _ => Λ))
  · intro t
    change (∫ z, Λ * z (t / Λ ^ 4) ∂μ) = ∫ z, z t ∂ν
    rw [integral_const_mul, hMeanμ, hMeanν, mul_zero]
  · intro s t
    change cov[fun z => Λ * z (s / Λ ^ 4), fun z => Λ * z (t / Λ ^ 4); μ] = cov[fun z => z s, fun z => z t; ν]
    rw [covariance_const_mul_left, covariance_const_mul_right, hCovμ, hCovν]
    change Λ * (Λ * planeLifetimeCovariance X.val.val (s / Λ ^ 4) (t / Λ ^ 4)) =
      planeLifetimeCovariance (scaledRadialLifetime Λ X.val.val) s t
    rw [planeLifetimeCovariance_dilation Λ hΛ X.val]
    ring

/-- The original two-sided joint lifetime–label law obeys the same exact
dilation, so any scale invariance of its lifetime transfers to all labels. -/
theorem planeSnakeLifetimeLabelLaw_dilation (Λ : ℝ) (hΛ : 0 < Λ)
    (ν : ProbabilityMeasure PlaneSnakeTransientLifetime) :
    (planeSnakeLifetimeLabelLaw ν).toMeasure.map
        (fun p => (scaledPlaneSnakeLifetime Λ hΛ p.1, scaledFiniteSnakeLabels Λ p.2)) =
      (planeSnakeLifetimeLabelLaw (ν.map (scaledPlaneSnakeLifetime Λ hΛ))).toMeasure := by
  let K : Kernel PlaneSnakeTransientLifetime C(ℝ, ℝ) := planeSnakeLabelKernel.comap Subtype.val measurable_subtype_coe
  let _ : IsMarkovKernel K := Kernel.IsMarkovKernel.comap _ measurable_subtype_coe
  let f := scaledPlaneSnakeLifetime Λ hΛ
  let g := scaledFiniteSnakeLabels Λ
  have hf : Measurable f := measurable_scaledPlaneSnakeLifetime Λ hΛ
  have hg : Measurable g := measurable_scaledFiniteSnakeLabels Λ
  have hMap : Measurable (fun p : PlaneSnakeTransientLifetime × C(ℝ, ℝ) => (f p.1, g p.2)) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  change (ν.toMeasure ⊗ₘ K).map _ = ν.toMeasure.map f ⊗ₘ K
  ext S hS
  rw [Measure.map_apply hMap hS, Measure.compProd_apply (hMap hS), Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hf]
  apply lintegral_congr_ae
  refine ae_of_all _ (fun X => ?_)
  have hRead : MeasurableSet (Prod.mk (f X) ⁻¹' S) := measurable_prodMk_left hS
  change (planeSnakeLabelKernel X.val) (g ⁻¹' (Prod.mk (f X) ⁻¹' S)) =
    (planeSnakeLabelKernel (scaledPlaneSnakeLifetime Λ hΛ X).val) (Prod.mk (f X) ⁻¹' S)
  rw [← planeSnakeLabelKernel_dilation Λ hΛ X, Measure.map_apply hg hRead]

end WP.V5.Brownian.TangentCoding
