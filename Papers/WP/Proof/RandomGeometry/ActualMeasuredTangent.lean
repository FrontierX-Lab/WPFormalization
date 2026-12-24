import Papers.WP.Proof.RandomGeometry.ActualMeasuredReroot
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualCLGCanonicalTangent
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteBallReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneRadialWienerEscape
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGActualLifetimeTripletDensity

/-! Appendix Y.6 on the normalized finite snake with an independent uniform
time and on the same canonical plane for all scales. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal NNReal unitInterval

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open WP.V5.Brownian WP.V5.Brownian.TangentCoding WP.V5.MeasuredGeometry
open WP.V5.Local.Statements WP.V5.Brownian.AnalyticClosure
open WP.V5.MeasuredGeometry.CompactProper WP.V5.MeasuredGeometry.CompactGlobal
open WP.V5.Brownian.MeasuredReroot WP.V5.Local.QuotientClassBorel

theorem joint_CLG_lifetime_source :
    ∀ (r : ℝ≥0), 0 < r → ∀ ε : ℝ≥0, 0 < ε →
      ∃ Λ₀ : ℝ≥0, 0 < Λ₀ ∧ ∀ (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)), Λ₀ ≤ Λ →
        CLGLocalizedPathPair normalizedFiniteSnakeLaw.toMeasure
          (originalCLGPlaneLaw actual_radialWiener_escapes).toMeasure r Λ hΛ ε :=
  actual_CLG_canonical_lifetime_source actual_radialWiener_escapes
    (actual_clgLifetimeTripletDensity actual_radialWiener_escapes)

theorem joint_CLG_intermediate_scale :
    ∀ (r : ℝ≥0) (hr : 0 < r) (ε : ℝ≥0), 0 < ε →
      ∃ τ : ℝ≥0, 0 < τ ∧ ∀ α : ℝ≥0, ∀ hα : 0 < α, α < τ →
        let tangentScale := ((r : ℝ) / α * cWP).toNNReal
        let hTangent : 0 < (tangentScale : ℝ) := Real.toNNReal_pos.mpr
          (mul_pos (div_pos (by exact_mod_cast hr) hα) actual_cWP_pos)
        CLGLocalizedPathPair normalizedFiniteSnakeLaw.toMeasure
          (originalCLGPlaneLaw actual_radialWiener_escapes).toMeasure r tangentScale hTangent ε :=
  actual_CLG_canonical_intermediate_scale actual_radialWiener_escapes
    (actual_clgLifetimeTripletDensity actual_radialWiener_escapes)

theorem joint_measured_Y14 :
    ∀ (r : ℝ≥0), 0 < r → ∀ (ε : ℝ≥0), 0 < ε →
      ∃ Λ₀ : ℝ≥0, 0 < Λ₀ ∧ ∀ (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)), Λ₀ ≤ Λ →
        ∃ Q : Measure (ProperGHP × ProperGHP), IsProbabilityMeasure Q ∧
          Q.map Prod.fst = normalizedFiniteSnakeLaw.toMeasure.map
            (fun w => toProperGHP (scaledUnitSphere Λ hΛ w)) ∧
          Q.map Prod.snd = (originalCLGPlaneLaw actual_radialWiener_escapes).toMeasure.map
            (fun w => toProperGHP (labelledPlane w.val)) ∧
          1 - (ε : ℝ≥0∞) ≤ Q {xy | measuredBall xy.1 r = measuredBall xy.2 r} :=
  actual_measured_Y14_on_canonical_snakes actual_radialWiener_escapes
    (actual_clgLifetimeTripletDensity actual_radialWiener_escapes)

/-- Rerooting before scaling pushes forward the whole sphere measure,
including the factor Λ^4 on the area. -/
theorem joint_volume_rooted_Y14 :
    ∀ (r : ℝ≥0), 0 < r → ∀ (ε : ℝ≥0), 0 < ε →
      ∃ Λ₀ : ℝ≥0, 0 < Λ₀ ∧ ∀ (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)), Λ₀ ≤ Λ →
        ∃ Q : Measure (ProperGHP × ProperGHP), IsProbabilityMeasure Q ∧
          Q.map Prod.fst = (normalizedFiniteSnakeLaw.toMeasure.prod (volume : Measure I)).map
            (fun p => compactToProperClass
              (compactGHPRescale Λ hΛ (Λ^4) (measuredUnitSphereAt p.1 p.2))) ∧
          Q.map Prod.snd = (originalCLGPlaneLaw actual_radialWiener_escapes).toMeasure.map
            (fun w => toProperGHP (labelledPlane w.val)) ∧
          1 - (ε : ℝ≥0∞) ≤ Q {xy | measuredBall xy.1 r = measuredBall xy.2 r} := by
  intro r hr ε hε
  obtain ⟨Λ₀, h₀, hQ⟩ := joint_measured_Y14 r hr ε hε
  refine ⟨Λ₀, h₀, ?_⟩
  intro Λ hΛ hLarge
  obtain ⟨Q, hP, hF, hG, hball⟩ := hQ Λ hΛ hLarge
  refine ⟨Q, hP, hF.trans ?_, hG, hball⟩
  let _ : MetricSpace CompactGHP := compactClassMetric
  let f : CompactGHP → ProperGHP := compactToProperClass ∘ compactGHPRescale Λ hΛ (Λ^4)
  have hf : Measurable f := measurable_compactToProperClass.comp
    (compact_ghp_rescale_lipschitz Λ hΛ (Λ^4)).continuous.measurable
  have h0 : Measurable (fun w => measuredUnitSphereAt w 0) :=
    Measurable.of_uncurry_right (f := measuredUnitSphereAt) measurable_measuredUnitSphereAt
  have he (w : LifetimeLabelPaths) :
      toProperGHP (scaledUnitSphere Λ hΛ w) = f (measuredUnitSphereAt w 0) := by
    rw [measuredUnitSphereAt_zero]
    rfl
  simp_rw [he]
  change normalizedFiniteSnakeLaw.toMeasure.map (f ∘ (fun w => measuredUnitSphereAt w 0)) =
    (normalizedFiniteSnakeLaw.toMeasure.prod (volume : Measure I)).map
      (f ∘ (fun p : LifetimeLabelPaths × I => measuredUnitSphereAt p.1 p.2))
  rw [← Measure.map_map hf h0, ← Measure.map_map hf measurable_measuredUnitSphereAt]
  exact congrArg (Measure.map f) joint_normalized_measured_reroot

end WP.V5.Brownian.BC.WPQStarClassCoupling
