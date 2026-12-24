import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.NormalizedFiniteSnake
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.GaussianWindowLaw

/-! The finite source in the measured tangent coupling is the joint
dilation of the unit excursion and label law, on the same contour paths. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WP.V5.Brownian.TangentCoding

/-- Dilation of the original labels by `Λ` at duration `Λ ^ 4`. -/
def scaledFiniteSnakeLabels (Λ : ℝ) (z : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨dilatedPath (Λ ^ 4) Λ z, continuous_dilatedPath (Λ ^ 4) Λ z z.continuous⟩

theorem measurable_scaledFiniteSnakeLabels (Λ : ℝ) : Measurable (scaledFiniteSnakeLabels Λ) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    measurable_const.mul (ContinuousMap.measurable_eval (t / Λ ^ 4))

private def restrictFinitePath (T : ℝ) (z : C(ℝ, ℝ)) : C(Icc 0 T, ℝ) :=
  ⟨fun t => z (t : ℝ), z.continuous.comp continuous_subtype_val⟩

private theorem measurable_restrictFinitePath (T : ℝ) : Measurable (restrictFinitePath T) := by
  let _ : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (t : ℝ)

private theorem div_projIcc (T : ℝ) (hT : 0 < T) (t : ℝ) :
    (projIcc 0 T hT.le t : ℝ) / T = (projIcc 0 1 zero_le_one (t / T) : ℝ) := by
  change max 0 (min T t) / T = max 0 (min 1 (t / T))
  rw [← max_div_div_right hT.le, ← min_div_div_right hT.le, zero_div, div_self hT.ne']

/-- At every valid unit lifetime, the same duration and label dilation
transports the continuous conditional Gaussian law. -/
theorem finiteSnakeRealLabelKernel_dilation (Λ : ℝ) (hΛ : 0 < Λ) (e : FiniteSnakeHolderLifetime 1) :
    (finiteSnakeRealLabelKernel zero_le_one e).map (scaledFiniteSnakeLabels Λ) =
      finiteSnakeRealLabelKernel (pow_nonneg hΛ.le 4) (scaleFiniteSnakeHolderLifetime Λ hΛ e) := by
  let T := Λ ^ 4
  have hT : 0 < T := pow_pos hΛ 4
  let _ : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let eT := scaleFiniteSnakeHolderLifetime Λ hΛ e
  let μ := finiteSnakeRealLabelKernel zero_le_one e
  let ν := finiteSnakeRealLabelKernel hT.le eT
  let r := (scaleFiniteTime T hT).symm
  let givenLabels := scaledFiniteSnakeLabels Λ
  let read := restrictFinitePath T
  let extend := extendDurationPath hT.le
  let extendUnit := extendDurationPath (zero_le_one : (0 : ℝ) ≤ 1)
  have hRead : Measurable read := measurable_restrictFinitePath T
  have hGiven : Measurable givenLabels := measurable_scaledFiniteSnakeLabels Λ
  have hExtend : Measurable extend := measurable_extendDurationPath hT.le
  have hExtendUnit : Measurable extendUnit := measurable_extendDurationPath zero_le_one
  have hgμ := finiteSnakeRealLabelKernel_moments zero_le_one e
  have hgν := finiteSnakeRealLabelKernel_moments hT.le eT
  have hScaledGaussian : IsGaussianProcess (fun (t : Icc 0 T) (z : C(ℝ, ℝ)) => Λ * z (r t : ℝ)) μ :=
    ((hgμ.1.comp_right r).smul (fun _ => Λ))
  have hReadLaw : μ.map (read ∘ givenLabels) = ν.map read := by
    apply gaussian_continuous_readout_law_eq μ ν (read ∘ givenLabels) read (hRead.comp hGiven) hRead
      hScaledGaussian hgν.1
    · intro t
      change (∫ z, Λ * z (r t : ℝ) ∂μ) = ∫ z, z (t : ℝ) ∂ν
      rw [integral_const_mul, hgμ.2.1 _ (r t).property, hgν.2.1 _ t.property, mul_zero]
    · intro s t
      change cov[fun z => Λ * z (r s : ℝ), fun z => Λ * z (r t : ℝ); μ] =
        cov[fun z => z (s : ℝ), fun z => z (t : ℝ); ν]
      rw [covariance_const_mul_left, covariance_const_mul_right,
        hgμ.2.2 _ (r s).property _ (r t).property, hgν.2.2 _ s.property _ t.property]
      have hCov := finiteLifetimeCovariance_dilation T (Λ ^ 2) hT (pow_pos hΛ 2) e.val (r s) (r t)
      rw [(scaleFiniteTime T hT).apply_symm_apply s, (scaleFiniteTime T hT).apply_symm_apply t] at hCov
      change finiteLifetimeCovariance eT.val (s : ℝ) (t : ℝ) = _ at hCov
      rw [hCov]
      ring
  have hPositive : μ = (finiteSnakeLabelKernel zero_le_one e).map extendUnit :=
    Kernel.map_apply _ hExtendUnit e
  have hScaled : ν = (finiteSnakeLabelKernel hT.le eT).map extend := Kernel.map_apply _ hExtend eT
  have hUnscalePath (z : C(Icc 0 1, ℝ)) :
      extend (read (givenLabels (extendUnit z))) = givenLabels (extendUnit z) := by
    ext t
    change Λ * z (projIcc 0 1 zero_le_one ((projIcc 0 T hT.le t : ℝ) / T)) =
      Λ * z (projIcc 0 1 zero_le_one (t / T))
    rw [div_projIcc T hT t, projIcc_val]
  have hScalePath (z : C(Icc 0 T, ℝ)) : extend (read (extend z)) = extend z := by
    ext t
    change z (projIcc 0 T hT.le (projIcc 0 T hT.le t : ℝ)) = z (projIcc 0 T hT.le t)
    rw [projIcc_val]
  have hLeft : μ.map (extend ∘ (read ∘ givenLabels)) = μ.map givenLabels := by
    rw [hPositive, Measure.map_map (hExtend.comp (hRead.comp hGiven)) hExtendUnit,
      Measure.map_map hGiven hExtendUnit]
    exact congrArg (fun f => (finiteSnakeLabelKernel zero_le_one e).map f) (funext hUnscalePath)
  have hRight : ν.map (extend ∘ read) = ν := by
    rw [hScaled, Measure.map_map (hExtend.comp hRead) hExtend]
    exact congrArg (fun f => (finiteSnakeLabelKernel hT.le eT).map f) (funext hScalePath)
  have hFull := congrArg (Measure.map extend) hReadLaw
  rw [Measure.map_map hExtend (hRead.comp hGiven), Measure.map_map hExtend hRead, hLeft, hRight] at hFull
  exact hFull

/-- The scaled lifetime and label pair from the unit snake is exactly
the actual conditional Gaussian source at duration `Λ ^ 4`. -/
theorem normalizedFiniteSnakeLaw_dilation (Λ : ℝ) (hΛ : 0 < Λ) :
    normalizedFiniteSnakeLaw.toMeasure.map
        (fun p => (scaledRadialLifetime Λ p.1, scaledFiniteSnakeLabels Λ p.2)) =
      (finiteSnakeLifetimeLabelLaw (pow_nonneg hΛ.le 4) (scaledExcursionRadialBridgeLaw Λ)).toMeasure := by
  let hT : 0 ≤ Λ ^ 4 := pow_nonneg hΛ.le 4
  let eScale := scaledRadialLifetime Λ
  let zScale := scaledFiniteSnakeLabels Λ
  let ν := normalizedExcursionRadialBridgeLaw.toMeasure
  let κ₁ := finiteSnakeLabelKernelOnPaths (zero_le_one : (0 : ℝ) ≤ 1)
  let κT := finiteSnakeLabelKernelOnPaths hT
  have heScale : Measurable eScale := measurable_scaledRadialLifetime Λ
  have hzScale : Measurable zScale := measurable_scaledFiniteSnakeLabels Λ
  have hBoth : Measurable (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => (eScale p.1, zScale p.2)) :=
    (heScale.comp measurable_fst).prodMk (hzScale.comp measurable_snd)
  change (ν ⊗ₘ κ₁).map _ = (ν.map eScale) ⊗ₘ κT
  ext S hS
  rw [Measure.map_apply hBoth hS, Measure.compProd_apply (hBoth hS), Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) heScale]
  apply lintegral_congr_ae
  filter_upwards [ae_holder_normalizedExcursionRadialBridgeLaw] with e he
  let eGood : FiniteSnakeHolderLifetime 1 := ⟨e, he⟩
  let eScaled := scaleFiniteSnakeHolderLifetime Λ hΛ eGood
  have hScale : (κ₁ e).map zScale = κT (eScale e) := by
    change (finiteSnakeLabelKernelOnPaths zero_le_one eGood.val).map zScale =
      finiteSnakeLabelKernelOnPaths hT eScaled.val
    rw [finiteSnakeLabelKernelOnPaths_apply_of_valid, finiteSnakeLabelKernelOnPaths_apply_of_valid]
    exact finiteSnakeRealLabelKernel_dilation Λ hΛ eGood
  have hSection : MeasurableSet (Prod.mk (eScale e) ⁻¹' S) := measurable_prodMk_left hS
  change κ₁ e (zScale ⁻¹' (Prod.mk (eScale e) ⁻¹' S)) = κT (eScale e) (Prod.mk (eScale e) ⁻¹' S)
  rw [← Measure.map_apply hzScale hSection, hScale]

end WP.V5.Brownian.TangentCoding
