import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteMatrixReroot
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteSnakeContourMap
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.GaussianWindowLaw
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Conditional label kernels after changing the root of the original unit
finite snake. The four-term covariance is computed in the same lifetime
that supplies the recoded chain metric. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped unitInterval ContinuousMap NNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

private def restrictUnitSnakePath (z : C(ℝ, ℝ)) : C(I, ℝ) :=
  ⟨fun t => z (t : ℝ), z.continuous.comp continuous_subtype_val⟩

private theorem measurable_restrictUnitSnakePath : Measurable restrictUnitSnakePath :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (t : ℝ)

private theorem extend_restrict_extendUnitPath (z : C(I, ℝ)) :
    extendDurationPath zero_le_one (restrictUnitSnakePath (extendDurationPath zero_le_one z)) =
      extendDurationPath zero_le_one z := by
  ext t
  change z (projIcc 0 1 zero_le_one (projIcc 0 1 zero_le_one t : ℝ)) =
    z (projIcc 0 1 zero_le_one t)
  rw [projIcc_val]

private theorem extend_restrict_recodeUnitContourLabels (r : I) (z : C(ℝ, ℝ)) :
    extendDurationPath zero_le_one (restrictUnitSnakePath (recodeUnitContourLabels r z)) =
      recodeUnitContourLabels r z := by
  by_cases hz : z 1 = z 0
  · rw [recodeUnitContourLabels, dite_eq_left hz]
    exact extend_restrict_extendUnitPath _
  · rw [recodeUnitContourLabels, dite_eq_right hz]
    rfl

private theorem isGaussianProcess_contourIncrements {P : Measure C(ℝ, ℝ)}
    (r : I) (h : IsGaussianProcess (fun (t : I) (z : C(ℝ, ℝ)) => z (t : ℝ)) P) :
    IsGaussianProcess (fun (t : I) (z : C(ℝ, ℝ)) => z (finiteContourRotate r t : ℝ) - z r) P := by
  classical
  apply h.of_isGaussianProcess
  intro t
  let u := finiteContourRotate r t
  let J : Finset I := {r, u}
  let a : J := ⟨u, by simp [J]⟩
  let b : J := ⟨r, by simp [J]⟩
  let L : (J → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) a) -
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) b)
  exact ⟨J, L, fun _ => rfl⟩

private theorem covariance_eq_of_eventuallyEq {μ : Measure C(ℝ, ℝ)}
    {X Y X' Y' : C(ℝ, ℝ) → ℝ} (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    cov[X, Y; μ] = cov[X', Y'; μ] := by
  unfold covariance
  rw [integral_congr_ae hX, integral_congr_ae hY]
  apply integral_congr_ae
  filter_upwards [hX, hY] with z hx hy
  rw [hx, hy]

/-- Assuming the old and rerooted lifetimes lie in the Hölder support,
the original conditional Gaussian kernel is carried to the exact kernel
of the rerooted lifetime. -/
theorem finiteSnakeLabelKernelOnPaths_recodeUnitContourLabels (r : I) (e : C(ℝ, ℝ))
    (he : e ∈ rootedUnitContourLifetimes)
    (hOld : ∃ K : ℝ≥0, HolderOnWith K (1 / 8) e (Icc 0 1))
    (hNew : ∃ K : ℝ≥0, HolderOnWith K (1 / 8) (recodeUnitContourLifetime r e) (Icc 0 1)) :
    (finiteSnakeLabelKernelOnPaths zero_le_one e).map (recodeUnitContourLabels r) =
      finiteSnakeLabelKernelOnPaths zero_le_one (recodeUnitContourLifetime r e) := by
  let E := recodeUnitContourLifetime r e
  have hNonnegative : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ E t := by
    intro t ht
    rw [recodeUnitContourLifetime_apply_mem r (⟨t, ht⟩ : I) e he]
    exact (rerootedUnitContourLifetime_rooted e he.1 he.2.1 he.2.2 r).2.2.2 t
  let eOld : FiniteSnakeHolderLifetime 1 := ⟨e, he.2.2, hOld⟩
  let eNew : FiniteSnakeHolderLifetime 1 := ⟨E, hNonnegative, hNew⟩
  let μ := finiteSnakeRealLabelKernel zero_le_one eOld
  let ν := finiteSnakeRealLabelKernel zero_le_one eNew
  change (finiteSnakeLabelKernelOnPaths zero_le_one eOld.val).map (recodeUnitContourLabels r) =
    finiteSnakeLabelKernelOnPaths zero_le_one eNew.val
  rw [finiteSnakeLabelKernelOnPaths_apply_of_valid, finiteSnakeLabelKernelOnPaths_apply_of_valid]
  change μ.map (recodeUnitContourLabels r) = ν
  obtain ⟨hGX, hMX, hCX⟩ := finiteSnakeRealLabelKernel_moments zero_le_one eOld
  obtain ⟨hGY, hMY, hCY⟩ := finiteSnakeRealLabelKernel_moments zero_le_one eNew
  have hSeam : ∀ᵐ z ∂μ, z 1 = z 0 := by
    filter_upwards [finiteSnakeRealLabelKernel_ae_treeLabels zero_le_one eOld] with z hz
    exact (hz 0 1 (finiteTreeSame_zero_one_of_nonneg e he.1 he.2.1 he.2.2)).symm
  let f := restrictUnitSnakePath ∘ recodeUnitContourLabels r
  let g := restrictUnitSnakePath
  have hf : Measurable f :=
    measurable_restrictUnitSnakePath.comp (measurable_recodeUnitContourLabels r)
  have hg : Measurable g := measurable_restrictUnitSnakePath
  let u := finiteContourRotate r
  have hRead (t : I) : (fun z => z (u t : ℝ) - z r) =ᵐ[μ] fun z => f z t := by
    filter_upwards [hSeam] with z hz
    change z (u t : ℝ) - z r = recodeUnitContourLabels r z t
    rw [recodeUnitContourLabels_apply_mem r t z hz, rotatedUnitContourLabels_apply]
    rfl
  have hJoint : IsGaussianProcess (fun (t : I) z => f z t) μ :=
    (isGaussianProcess_contourIncrements r hGX).congr hRead
  have hLp (t : I) : MemLp (fun z : C(ℝ, ℝ) => z (t : ℝ)) 2 μ :=
    (hGX.hasGaussianLaw_eval t).memLp_two
  have hLaw : μ.map f = ν.map g := by
    apply gaussian_continuous_readout_law_eq μ ν f g hf hg hJoint hGY
    · intro t
      change (∫ z, f z t ∂μ) = ∫ z : C(ℝ, ℝ), z (t : ℝ) ∂ν
      rw [← integral_congr_ae (hRead t),
        integral_sub ((hLp (u t)).integrable (by norm_num)) ((hLp r).integrable (by norm_num)),
        hMX _ (u t).property, hMX _ r.property, hMY _ t.property, sub_self]
    · intro s t
      have hCov := covariance_eq_of_eventuallyEq (hRead s).symm (hRead t).symm
      rw [hCov, covariance_fun_sub_fun_sub (hLp (u s)) (hLp r) (hLp (u t)) (hLp r),
        hCX _ (u s).property _ (u t).property, hCX _ (u s).property _ r.property,
        hCX _ r.property _ (u t).property, hCX _ r.property _ r.property]
      change _ = cov[fun z : C(ℝ, ℝ) => z (s : ℝ), fun z : C(ℝ, ℝ) => z (t : ℝ); ν]
      rw [hCY _ s.property _ t.property]
      linarith only [finiteLifetimeCovariance_recodeUnitContourLifetime r s t e he]
  let extend := extendDurationPath (zero_le_one : (0 : ℝ) ≤ 1)
  have hExtend : Measurable extend := measurable_extendDurationPath zero_le_one
  have hLeft : extend ∘ f = recodeUnitContourLabels r :=
    funext (extend_restrict_recodeUnitContourLabels r)
  have hRight : ν.map (extend ∘ g) = ν := by
    have hν : ν = (finiteSnakeLabelKernel zero_le_one eNew).map extend :=
      Kernel.map_apply _ hExtend eNew
    rw [hν, Measure.map_map (hExtend.comp hg) hExtend]
    exact congrArg (Measure.map · (finiteSnakeLabelKernel zero_le_one eNew))
      (funext extend_restrict_extendUnitPath)
  have hFull := congrArg (Measure.map extend) hLaw
  rw [Measure.map_map hExtend hf, Measure.map_map hExtend hg, hLeft, hRight] at hFull
  exact hFull

/-- The exact conditional Gaussian construction lifts normalized radial
lifetime invariance to the full original snake head law. -/
theorem normalizedFiniteSnakeLaw_recode_of_radialBridge_law (r : I)
    (hLife : normalizedExcursionRadialBridgeLaw.toMeasure.map (recodeUnitContourLifetime r) =
      normalizedExcursionRadialBridgeLaw.toMeasure) :
    normalizedFiniteSnakeLaw.toMeasure.map (recodeUnitFiniteSnake r) =
      normalizedFiniteSnakeLaw.toMeasure := by
  let ν := normalizedExcursionRadialBridgeLaw.toMeasure
  let κ := finiteSnakeLabelKernelOnPaths (zero_le_one : (0 : ℝ) ≤ 1)
  let f := recodeUnitContourLifetime r
  let g := recodeUnitContourLabels r
  let S : Set C(ℝ, ℝ) := {e | (∀ t ∈ Icc 0 1, 0 ≤ e t) ∧
    ∃ K : ℝ≥0, HolderOnWith K (1 / 8) e (Icc 0 1)}
  have hf : Measurable f := measurable_recodeUnitContourLifetime r
  have hg : Measurable g := measurable_recodeUnitContourLabels r
  have hBoth : Measurable (recodeUnitFiniteSnake r) := measurable_recodeUnitFiniteSnake r
  have hRecoded : ∀ᵐ e ∂ν, f e ∈ S := by
    apply ae_of_ae_map hf.aemeasurable
    change ∀ᵐ e ∂ν.map f, e ∈ S
    rw [hLife]
    exact ae_holder_normalizedExcursionRadialBridgeLaw
  change (ν ⊗ₘ κ).map _ = ν ⊗ₘ κ
  have hTransport : (ν ⊗ₘ κ).map (recodeUnitFiniteSnake r) = (ν.map f) ⊗ₘ κ := by
    ext U hU
    rw [Measure.map_apply hBoth hU, Measure.compProd_apply (hBoth hU), Measure.compProd_apply hU,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hU) hf]
    apply lintegral_congr_ae
    filter_upwards [ae_holder_normalizedExcursionRadialBridgeLaw,
      ae_endpoints_normalizedExcursionRadialBridgeLaw, hRecoded] with e hOld hEnds hNew
    have he : e ∈ rootedUnitContourLifetimes := ⟨hEnds.1, hEnds.2, hOld.1⟩
    have hLabel : (κ e).map g = κ (f e) :=
      finiteSnakeLabelKernelOnPaths_recodeUnitContourLabels r e he hOld.2 hNew.2
    have hSection : MeasurableSet (Prod.mk (f e) ⁻¹' U) := measurable_prodMk_left hU
    change κ e (g ⁻¹' (Prod.mk (f e) ⁻¹' U)) = κ (f e) (Prod.mk (f e) ⁻¹' U)
    rw [← Measure.map_apply hg hSection, hLabel]
  exact hTransport.trans (congrArg (fun m : Measure C(ℝ, ℝ) => m ⊗ₘ κ) hLife)

/-- The only stochastic input needed for the original fixed-time
contour reroot relation is invariance of the normalized radial lifetime. -/
theorem originalFiniteContourReroot_of_normalizedRadialBridge_law
    (hLife : ∀ r : I, normalizedExcursionRadialBridgeLaw.toMeasure.map
      (recodeUnitContourLifetime r) = normalizedExcursionRadialBridgeLaw.toMeasure) :
    OriginalFiniteContourReroot normalizedFiniteSnakeLaw.toMeasure := by
  intro r
  exact ⟨recodeUnitFiniteSnake r, measurable_recodeUnitFiniteSnake r,
    normalizedFiniteSnakeLaw_recode_of_radialBridge_law r (hLife r),
    normalizedFiniteSnakeLaw_ae_recodeUnitFiniteSnake_chainEDistance r⟩

end WP.V5.Brownian.MeasuredReroot
