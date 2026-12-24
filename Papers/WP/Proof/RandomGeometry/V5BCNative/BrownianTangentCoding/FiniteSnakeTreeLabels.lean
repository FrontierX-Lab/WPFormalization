import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ScaledFiniteSnakeLaw

/-! The finite conditional Gaussian labels descend to the lifetime tree
simultaneously at all contour times. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory ProbabilityTheory

namespace WP.V5.Brownian.TangentCoding

private theorem finite_lifetime_covariance_self (e : C(ℝ, ℝ)) (t : ℝ) :
    finiteLifetimeCovariance e t t = e t := by
  change sInf (e '' uIcc t t) = e t
  rw [uIcc_self, image_singleton, csInf_singleton]

private theorem finiteSnakeRealLabelKernel_ae_pair_of_treeSame {T : ℝ} (hT : 0 ≤ T)
    (e : FiniteSnakeHolderLifetime T) (s t : Icc 0 T) (hSame : finiteTreeSame T e.val s t) :
    ∀ᵐ z : C(ℝ, ℝ) ∂finiteSnakeRealLabelKernel hT e, z s = z t := by
  obtain ⟨hG, hMean, hCov⟩ := finiteSnakeRealLabelKernel_moments hT e
  have hs := (hG.hasGaussianLaw_eval s).memLp_two
  have ht := (hG.hasGaussianLaw_eval t).memLp_two
  have hDiff := hG.hasGaussianLaw_fun_sub (s := s) (t := t)
  have hLaw : HasLaw (fun z : C(ℝ, ℝ) => z s - z t) (Measure.dirac 0) (finiteSnakeRealLabelKernel hT e) := by
    refine ⟨hDiff.aemeasurable, ?_⟩
    have hVar : Var[fun z : C(ℝ, ℝ) => z s - z t; finiteSnakeRealLabelKernel hT e] = 0 := by
      rw [← covariance_self hDiff.aemeasurable, covariance_fun_sub_fun_sub hs ht hs ht,
        covariance_comm (fun z : C(ℝ, ℝ) => z t) (fun z => z s),
        hCov s s.property s s.property, hCov t t.property t t.property,
        hCov s s.property t t.property, finite_lifetime_covariance_self, finite_lifetime_covariance_self]
      change e.val s + e.val t - 2 * finiteLifetimeCovariance e.val s t = 0 at hSame
      linarith only [hSame]
    rw [hDiff.map_eq_gaussianReal, integral_sub (hG.hasGaussianLaw_eval s).integrable
      (hG.hasGaussianLaw_eval t).integrable, hMean s s.property, hMean t t.property,
      sub_self, hVar, Real.toNNReal_zero, gaussianReal_zero_var]
  filter_upwards [hLaw.ae_eq_of_dirac] with z hz
  exact sub_eq_zero.mp hz

/-- The same continuous sample has equal labels at every pair of
representatives of a lifetime-tree point. -/
theorem finiteSnakeRealLabelKernel_ae_treeLabels {T : ℝ} (hT : 0 ≤ T)
    (e : FiniteSnakeHolderLifetime T) :
    ∀ᵐ z : C(ℝ, ℝ) ∂finiteSnakeRealLabelKernel hT e,
      ∀ s t : Icc 0 T, finiteTreeSame T e.val s t → z s = z t := by
  let pairs := {p : Icc (0 : ℝ) T × Icc 0 T // finiteTreeSame T e.val p.1 p.2}
  obtain ⟨D, hCountable, hDense⟩ := TopologicalSpace.exists_countable_dense pairs
  have heq (p : pairs) : ∀ᵐ z : C(ℝ, ℝ) ∂finiteSnakeRealLabelKernel hT e, z p.val.1 = z p.val.2 :=
    finiteSnakeRealLabelKernel_ae_pair_of_treeSame hT e p.val.1 p.val.2 p.property
  filter_upwards [(ae_ball_iff hCountable).mpr (fun p _ => heq p)] with z hz
  have hClosed : IsClosed {p : pairs | z p.val.1 = z p.val.2} := isClosed_eq (by fun_prop) (by fun_prop)
  intro s t hSame
  exact closure_minimal hz hClosed (hDense (⟨(s, t), hSame⟩ : pairs))

private theorem finiteSnakeRealLabelKernel_ae_zero_label {T : ℝ} (hT : 0 ≤ T)
    (e : FiniteSnakeHolderLifetime T) (t : Icc 0 T) (hZero : e.val t = 0) :
    ∀ᵐ z : C(ℝ, ℝ) ∂finiteSnakeRealLabelKernel hT e, z t = 0 := by
  obtain ⟨hG, hMean, hCov⟩ := finiteSnakeRealLabelKernel_moments hT e
  have hEval := hG.hasGaussianLaw_eval t
  apply HasLaw.ae_eq_of_dirac
  refine ⟨hEval.aemeasurable, ?_⟩
  rw [hEval.map_eq_gaussianReal, hMean t t.property, ← covariance_self hEval.aemeasurable,
    hCov t t.property t t.property, finite_lifetime_covariance_self, hZero, Real.toNNReal_zero, gaussianReal_zero_var]

private theorem measurableSet_finite_treeLabels (T : ℝ) :
    MeasurableSet {p : C(ℝ, ℝ) × C(ℝ, ℝ) |
      ∀ s t : Icc 0 T, finiteTreeSame T p.1 s t → p.2 s = p.2 t} := by
  let _ : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let bad (n : ℕ) : Set ((C(ℝ, ℝ) × C(ℝ, ℝ)) × (Icc (0 : ℝ) T × Icc 0 T)) :=
    {w | finiteTreeSame T w.1.1 w.2.1 w.2.2 ∧
      (1 : ℝ) / (n + 1) ≤ dist (w.1.2 w.2.1) (w.1.2 w.2.2)}
  have hBad (n : ℕ) : IsClosed (bad n) := by
    have hEquality : IsClosed {w : (C(ℝ, ℝ) × C(ℝ, ℝ)) × (Icc (0 : ℝ) T × Icc 0 T) |
        finiteTreeSame T w.1.1 w.2.1 w.2.2} :=
      (isClosed_finiteTreeSame T).preimage (continuous_fst.fst.prodMk continuous_snd)
    have hDist : Continuous (fun w : (C(ℝ, ℝ) × C(ℝ, ℝ)) × (Icc (0 : ℝ) T × Icc 0 T) =>
        dist (w.1.2 w.2.1) (w.1.2 w.2.2)) := by fun_prop
    exact hEquality.inter (isClosed_le continuous_const hDist)
  have hAll : {p : C(ℝ, ℝ) × C(ℝ, ℝ) | ∀ s t : Icc 0 T, finiteTreeSame T p.1 s t → p.2 s = p.2 t} =
      (⋃ n, Prod.fst '' bad n)ᶜ := by
    ext w
    constructor
    · intro h hFalse
      obtain ⟨n, ⟨⟨v, s, t⟩, hBadWitness, rfl⟩⟩ := mem_iUnion.mp hFalse
      have hSame := h s t hBadWitness.1
      have hDist := hBadWitness.2
      rw [hSame, dist_self] at hDist
      exact (not_le_of_gt (by positivity : 0 < (1 : ℝ) / (n + 1))) hDist
    · intro h s t hSame
      by_contra hne
      have hPos : 0 < dist (w.2 s) (w.2 t) := dist_pos.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hPos
      exact h (mem_iUnion.mpr ⟨n, (w, s, t), ⟨hSame, hn.le⟩, rfl⟩)
  rw [hAll]
  exact (MeasurableSet.iUnion fun n => (isClosedMap_fst_of_compactSpace _ (hBad n)).measurableSet).compl

/-- The joint finite snake law is supported on the original lifetime-tree
labeling constraint whenever the lifetime marginal is supported on the
domain of the kernel. -/
theorem finiteSnakeLifetimeLabelLaw_ae_treeLabels {T : ℝ} (hT : 0 ≤ T) (ν : ProbabilityMeasure C(ℝ, ℝ))
    (hValid : ∀ᵐ e : C(ℝ, ℝ) ∂ν.toMeasure, (∀ t ∈ Icc 0 T, 0 ≤ e t) ∧
      ∃ K : NNReal, HolderOnWith K (1 / 8) e (Icc 0 T)) :
    ∀ᵐ p : C(ℝ, ℝ) × C(ℝ, ℝ) ∂(finiteSnakeLifetimeLabelLaw hT ν).toMeasure,
      ∀ s t : Icc 0 T, finiteTreeSame T p.1 s t → p.2 s = p.2 t := by
  change ∀ᵐ p ∂ν.toMeasure ⊗ₘ finiteSnakeLabelKernelOnPaths hT,
    ∀ s t : Icc 0 T, finiteTreeSame T p.1 s t → p.2 s = p.2 t
  apply (Measure.ae_compProd_iff (measurableSet_finite_treeLabels T)).mpr
  filter_upwards [hValid] with e he
  let good : FiniteSnakeHolderLifetime T := ⟨e, he⟩
  change ∀ᵐ z : C(ℝ, ℝ) ∂finiteSnakeLabelKernelOnPaths hT good.val,
    ∀ s t : Icc 0 T, finiteTreeSame T good.val s t → z s = z t
  rw [finiteSnakeLabelKernelOnPaths_apply_of_valid]
  exact finiteSnakeRealLabelKernel_ae_treeLabels hT good

/-- The scaled finite source has one common label at all representatives
of every point of the original lifetime tree. -/
theorem scaledFiniteSnakeLaw_ae_treeLabels (Λ : ℝ) (hΛ : 0 < Λ) :
    ∀ᵐ p : C(ℝ, ℝ) × C(ℝ, ℝ) ∂
      (finiteSnakeLifetimeLabelLaw (pow_nonneg hΛ.le 4) (scaledExcursionRadialBridgeLaw Λ)).toMeasure,
      ∀ s t : Icc 0 (Λ ^ 4), finiteTreeSame (Λ ^ 4) p.1 s t → p.2 s = p.2 t :=
  finiteSnakeLifetimeLabelLaw_ae_treeLabels (pow_nonneg hΛ.le 4) (scaledExcursionRadialBridgeLaw Λ)
    (ae_holder_scaledExcursionRadialBridgeLaw Λ hΛ)

/-- Both representatives of the original root have label zero. -/
theorem normalizedFiniteSnakeLaw_ae_root_labels :
    ∀ᵐ p : C(ℝ, ℝ) × C(ℝ, ℝ) ∂normalizedFiniteSnakeLaw.toMeasure, p.2 0 = 0 ∧ p.2 1 = 0 := by
  change ∀ᵐ p : C(ℝ, ℝ) × C(ℝ, ℝ) ∂
    normalizedExcursionRadialBridgeLaw.toMeasure ⊗ₘ finiteSnakeLabelKernelOnPaths zero_le_one, p.2 0 = 0 ∧ p.2 1 = 0
  refine (Measure.ae_compProd_iff ?_).mpr ?_
  · exact (measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd) measurable_const).inter
      (measurableSet_eq_fun ((ContinuousMap.measurable_eval 1).comp measurable_snd) measurable_const)
  · filter_upwards [ae_holder_normalizedExcursionRadialBridgeLaw, ae_endpoints_normalizedExcursionRadialBridgeLaw] with e he hEnds
    let good : FiniteSnakeHolderLifetime 1 := ⟨e, he⟩
    change ∀ᵐ z : C(ℝ, ℝ) ∂finiteSnakeLabelKernelOnPaths zero_le_one good.val, z 0 = 0 ∧ z 1 = 0
    rw [finiteSnakeLabelKernelOnPaths_apply_of_valid]
    exact (finiteSnakeRealLabelKernel_ae_zero_label zero_le_one good ⟨0, by norm_num⟩ hEnds.1).and
      (finiteSnakeRealLabelKernel_ae_zero_label zero_le_one good ⟨1, by norm_num⟩ hEnds.2)

/-- The same dilated excursion and label path both begin and end at zero,
at the original duration `Λ ^ 4`. -/
theorem scaledFiniteSnakeLaw_ae_root_coordinates (Λ : ℝ) (hΛ : 0 < Λ) :
    ∀ᵐ p : C(ℝ, ℝ) × C(ℝ, ℝ) ∂
      (finiteSnakeLifetimeLabelLaw (pow_nonneg hΛ.le 4) (scaledExcursionRadialBridgeLaw Λ)).toMeasure,
      p.1 0 = 0 ∧ p.1 (Λ ^ 4) = 0 ∧ p.2 0 = 0 ∧ p.2 (Λ ^ 4) = 0 := by
  let f (p : C(ℝ, ℝ) × C(ℝ, ℝ)) := (scaledRadialLifetime Λ p.1, scaledFiniteSnakeLabels Λ p.2)
  have hM : Measurable f := ((measurable_scaledRadialLifetime Λ).comp measurable_fst).prodMk
    ((measurable_scaledFiniteSnakeLabels Λ).comp measurable_snd)
  have hLifetime : ∀ᵐ p : C(ℝ, ℝ) × C(ℝ, ℝ) ∂normalizedFiniteSnakeLaw.toMeasure, p.1 0 = 0 ∧ p.1 1 = 0 := by
    have hSrc : ∀ᵐ e : C(ℝ, ℝ) ∂normalizedFiniteSnakeLaw.toMeasure.fst, e 0 = 0 ∧ e 1 = 0 := by
      rw [normalizedFiniteSnakeLaw_fst]
      exact ae_endpoints_normalizedExcursionRadialBridgeLaw
    exact ae_of_ae_map measurable_fst.aemeasurable hSrc
  rw [← normalizedFiniteSnakeLaw_dilation Λ hΛ]
  refine (ae_map_iff hM.aemeasurable ?_).mpr ?_
  · exact (measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_fst) measurable_const).inter
      ((measurableSet_eq_fun ((ContinuousMap.measurable_eval (Λ ^ 4)).comp measurable_fst) measurable_const).inter
      ((measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd) measurable_const).inter
        (measurableSet_eq_fun ((ContinuousMap.measurable_eval (Λ ^ 4)).comp measurable_snd) measurable_const)))
  · filter_upwards [hLifetime, normalizedFiniteSnakeLaw_ae_root_labels] with p he hz
    change Λ ^ 2 * p.1 (0 / Λ ^ 4) = 0 ∧ Λ ^ 2 * p.1 (Λ ^ 4 / Λ ^ 4) = 0 ∧
      Λ * p.2 (0 / Λ ^ 4) = 0 ∧ Λ * p.2 (Λ ^ 4 / Λ ^ 4) = 0
    simp [he.1, he.2, hz.1, hz.2, div_self (pow_ne_zero 4 hΛ.ne')]

end WP.V5.Brownian.TangentCoding
