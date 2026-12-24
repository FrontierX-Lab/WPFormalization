import Papers.WP.Proof.RandomGeometry.V5BCNative.IntermediateCoupledScaling
import Papers.WP.Proof.RandomGeometry.V5BCNative.IntermediateWPReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalSphereBorel

/-! Apply the finite Y.13 comparison directly at the intermediate sample
size in the proof of Theorem 21.1. Both units use the literal original
hyperbolic area and distance scales. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.V5.MeasuredGeometry
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology unitInterval

namespace WP.V5.Brownian

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding

/-- Applying the observation scale to the original WP-normalized Brownian
code is exactly the single Brownian distance scaling on its same root and mass. -/
theorem compact_ghp_rescale_original_brownian_sphere
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (b : ℝ≥0) (w : LifetimeLabelPaths) (t : unitInterval) :
    compactGHPRescale a ha b (toCompactGHP (originalMeasuredSphereLimitAt c hc w t)) =
      toCompactGHP (scaleCompact (originalMeasuredSphereLimitAt 1 zero_lt_one w t)
        (a * c) (mul_pos ha hc) b) := by
  apply Quot.sound
  let X := originalMeasuredSphereLimitAt c hc w t
  let Y := originalMeasuredSphereLimitAt 1 zero_lt_one w t
  let U := (scaleCompact X a ha b).toPointedMeasured
  let V := (scaleCompact Y (a * c) (mul_pos ha hc) b).toPointedMeasured
  let e : U ≃ V := Equiv.refl (FiniteCodeSpace 1 w.1 w.2)
  have he : @Isometry U V U.metric.toEMetricSpace.toPseudoEMetricSpace
      V.metric.toEMetricSpace.toPseudoEMetricSpace (fun x => e x) := by
    apply @Isometry.of_dist_eq U V U.metric.toPseudoMetricSpace V.metric.toPseudoMetricSpace
    intro x y
    let Z := finiteCodePointedMeasured 1 zero_le_one w.1 w.2 w.2.continuous
    let D : Z → Z → ℝ := @dist Z Z.metric.toDist
    change (a * c) * (1 * D x y) = a * (c * D x y)
    ring
  exact ⟨⟨e, he⟩, rfl, Measure.map_id⟩

/-- On the literal genus-zero intermediate surfaces, the finite source
coupling of (Y.13) implies convergence of the actual intermediate trimmed
WP probability laws with their full area pushforwards. -/
theorem original_intermediate_wp_ghp_law_of_finite_coupling
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (S : ProbabilityMeasure (LifetimeLabelPaths × unitInterval))
    (code : ∀ n, Ω n → LifetimeLabelPaths × unitInterval) (hCode : ∀ n, Measurable (code n))
    (hSource : ∀ n, (P n).map (code n) = S.toMeasure)
    (R α : ℝ) (hR : 0 < R) (hα : 0 < α) (L : ℕ → ℝ) (hL : ∀ n, 0 < L n)
    (hScale : Tendsto L atTop atTop)
    (Γ : ∀ n, Ω n → Subgroup SL(2, ℝ))
    [∀ n w, DiscreteTopology (Γ n w)] [∀ n w, IsCancelSMul (Γ n w) ℍ]
    [∀ n w, Fintype (ParabolicCuspClass (Γ n w))]
    (o : ∀ n w, OrbitSurface (Γ n w)) (hFinite : ∀ n w, OrbitSurface.area (Γ n w) univ ≠ ⊤)
    (hSphere : ∀ n w, geometricGenus (Γ n w) (hFinite n w) = 0)
    (hCusps : ∀ n w, Fintype.card (ParabolicCuspClass (Γ n w)) = intermediateSize R α (L n) + 1) :
    let m n := intermediateSize R α (L n)
    let d n := (m n : ℝ) ^ (1 / 4 : ℝ)
    let hd n : 0 < d n := Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (pow_pos (div_pos (mul_pos hR (hL n)) hα) 4))) _
    let X n w := toCompactGHP (originalSphereScaledTrimPointedMeasured
      (Γ n w) (o n w) (hFinite n w) (d n)⁻¹ (inv_pos.mpr (hd n)))
    let C (p : LifetimeLabelPaths × unitInterval) := toCompactGHP
      (originalMeasuredSphereLimitAt cWP actual_cWP_pos p.1 p.2)
    let Y n w := toCompactGHP (scaledIntermediateTrimPointedMeasured
      (Γ n w) (o n w) (hFinite n w) (L n) (hL n))
    let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
    (∀ n, Measurable (X n)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < dist (X n w) (C (code n w))}) atTop (𝓝 0)) →
    ∃ hY : ∀ n, Measurable (Y n),
      let V (n : ℕ) : ProbabilityMeasure CompactGHP :=
        ⟨(P n).map (Y n), (Measure.isProbabilityMeasure_map_iff (hY n).aemeasurable).mpr inferInstance⟩
      Tendsto V atTop (𝓝 (S.map (fun p => toCompactGHP (scaleCompact
        (originalMeasuredSphereLimitAt 1 zero_lt_one p.1 p.2) (R / α * cWP)
        (mul_pos (div_pos hR hα) actual_cWP_pos) ((cWP * R / α) ^ 4).toNNReal)))) := by
  intro m d hd X C Y instMetric hX hDist
  let _ : MetricSpace CompactGHP := instMetric
  have hC : Measurable C := measurable_originalMeasuredSphereLimitAt cWP actual_cWP_pos
  let a n := d n / L n
  have ha n : 0 < a n := div_pos (hd n) (hL n)
  let b n := (2 * Real.pi * ((m n : ℝ) - 1) / (vWP * (L n) ^ 4)).toNNReal
  have hNorm := actual_intermediate_distance_and_area_normalization R α hR hα
  have hATendsto : Tendsto a atTop (𝓝 (R / α)) := hNorm.1.comp hScale
  have hBTendsto : Tendsto b atTop (𝓝 ((cWP * R / α) ^ 4).toNNReal) :=
    continuous_real_toNNReal.continuousAt.tendsto.comp (hNorm.2.comp hScale)
  have he n : Y n = compactGHPRescale (a n) (ha n) (b n) ∘ X n := by
    funext w
    exact actual_intermediate_wp_ghp_rescaling (Γ n w) (o n w) (hFinite n w) R α (L n)
      hR hα (hL n) (hSphere n w) (hCusps n w)
  have hY n : Measurable (Y n) := by
    rw [he n]
    exact (compact_ghp_rescale_lipschitz (a n) (ha n) (b n)).continuous.measurable.comp (hX n)
  refine ⟨hY, ?_⟩
  have hT := compact_ghp_law_of_coupled_rescaling P S C hC code hCode hSource X hX
    a ha b (R / α) (div_pos hR hα) ((cWP * R / α) ^ 4).toNNReal hATendsto hBTendsto hDist
  have hLimit : compactGHPRescale (R / α) (div_pos hR hα) ((cWP * R / α) ^ 4).toNNReal ∘ C =
      (fun p => toCompactGHP (scaleCompact (originalMeasuredSphereLimitAt 1 zero_lt_one p.1 p.2)
        (R / α * cWP) (mul_pos (div_pos hR hα) actual_cWP_pos) ((cWP * R / α) ^ 4).toNNReal)) := by
    funext p
    exact compact_ghp_rescale_original_brownian_sphere (R / α) cWP (div_pos hR hα)
      actual_cWP_pos ((cWP * R / α) ^ 4).toNNReal p.1 p.2
  rw [hLimit] at hT
  refine hT.congr' (Eventually.of_forall fun n => ?_)
  apply Subtype.ext
  exact congrArg ((P n).map) (he n).symm

end WP.V5.Brownian
