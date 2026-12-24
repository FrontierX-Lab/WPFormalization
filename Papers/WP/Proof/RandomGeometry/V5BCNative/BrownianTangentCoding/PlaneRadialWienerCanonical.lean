import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneRadialWienerSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneSnakeProperSource

/-! The original pair of independent BES(3) paths is supported on the
native lifetime carrier of the conditional plane label kernel. -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped NNReal ENNReal

namespace WP.V5.Brownian.TangentCoding

private theorem measurableSet_planeHolderLifetime :
    MeasurableSet {X : C(ℝ,ℝ) | (∀ t, 0 ≤ X t) ∧ X 0 = 0 ∧
      ∀ n : ℕ, ∃ K : ℝ≥0, HolderOnWith K (1 / 8) X (Icc (-((n:ℝ)+1)) (n+1))} := by
  have hN : MeasurableSet {X : C(ℝ,ℝ) | ∀ t, 0 ≤ X t} := by
    have hE : {X : C(ℝ,ℝ) | ∀ t, 0 ≤ X t} =
        ⋂ t : ℝ, {X : C(ℝ,ℝ) | (0:ℝ) ≤ X t} := by ext X; simp
    rw [hE]
    exact (isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)).measurableSet
  have h0 : MeasurableSet {X : C(ℝ,ℝ) | X 0 = 0} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
  have hH : MeasurableSet {X : C(ℝ,ℝ) | ∀ n : ℕ, ∃ K : ℝ≥0,
      HolderOnWith K (1 / 8) X (Icc (-((n:ℝ)+1)) (n+1))} := by
    have hE : {X : C(ℝ,ℝ) | ∀ n : ℕ, ∃ K : ℝ≥0,
        HolderOnWith K (1 / 8) X (Icc (-((n : ℝ)+1)) (n+1))} =
        ⋂ n : ℕ, {X : C(ℝ,ℝ) | ∃ K : ℝ≥0,
          HolderOnWith K (1 / 8) X (Icc (-((n:ℝ)+1)) (n+1))} := by ext X; simp
    rw [hE]
    exact MeasurableSet.iInter measurableSet_holderPlaneInterval
  exact hN.inter (h0.inter hH)

private theorem planeRadialWienerLaw_ae_holderCarrier :
    ∀ᵐ X : C(ℝ,ℝ) ∂planeRadialWienerLaw.toMeasure, (∀ t, 0 ≤ X t) ∧ X 0 = 0 ∧
      ∀ n : ℕ, ∃ K : ℝ≥0, HolderOnWith K (1 / 8) X (Icc (-((n:ℝ)+1)) (n+1)) := by
  have hN : MeasurableSet {X : C(ℝ,ℝ) | (∀ t, 0 ≤ X t) ∧ X 0 = 0} := by
    have hPos : IsClosed {X : C(ℝ,ℝ) | ∀ t, 0 ≤ X t} := by
      have hEq : {X : C(ℝ,ℝ) | ∀ t, 0 ≤ X t} =
          ⋂ t : ℝ, {X : C(ℝ,ℝ) | (0:ℝ) ≤ X t} := by ext X; simp
      rw [hEq]
      exact isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)
    exact hPos.measurableSet.inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)
  have hAnchor : ∀ᵐ X : C(ℝ,ℝ) ∂planeRadialWienerLaw.toMeasure, (∀ t, 0 ≤ X t) ∧ X 0 = 0 := by
    refine (ae_map_iff measurable_planeRadialWiener.aemeasurable hN).mpr ?_
    apply ae_of_all
    intro b
    exact ⟨planeRadialWiener_nonneg b,
      (planeRadialWiener_right b le_rfl).trans (by simp)⟩
  filter_upwards [hAnchor, ae_holder_planeRadialWienerLaw] with X hX hHolder
  exact ⟨hX.1,hX.2,hHolder⟩

private def planeHolderLifetimeMeasure : Measure PlaneSnakeHolderLifetime :=
  Measure.comap Subtype.val planeRadialWienerLaw.toMeasure

private theorem planeHolderLifetimeMeasure_pushforward :
    planeHolderLifetimeMeasure.map Subtype.val = planeRadialWienerLaw.toMeasure := by
  have hMap := map_comap_subtype_coe measurableSet_planeHolderLifetime planeRadialWienerLaw.toMeasure
  exact hMap.trans (Measure.restrict_eq_self_of_ae_mem planeRadialWienerLaw_ae_holderCarrier)

private theorem measurableSet_planeTransientLifetime :
    MeasurableSet {X : PlaneSnakeHolderLifetime | Tendsto X.val atBot atTop ∧ Tendsto X.val atTop atTop} :=
  measurable_subtype_coe
    (measurableSet_realPath_diverges_atBot.inter measurableSet_realPath_diverges_atTop)

theorem planeTransientLifetime_standardBorel : StandardBorelSpace PlaneSnakeTransientLifetime := by
  let _ : StandardBorelSpace PlaneSnakeHolderLifetime := measurableSet_planeHolderLifetime.standardBorel
  exact measurableSet_planeTransientLifetime.standardBorel

private def planeTransientLifetimeMeasure : Measure PlaneSnakeTransientLifetime :=
  Measure.comap Subtype.val planeHolderLifetimeMeasure

private theorem planeTransientLifetimeMeasure_pushforward (hEscape : ClassicalRadialWienerEscapes) :
    planeTransientLifetimeMeasure.map Subtype.val = planeHolderLifetimeMeasure := by
  have hMap := map_comap_subtype_coe measurableSet_planeTransientLifetime planeHolderLifetimeMeasure
  refine hMap.trans (Measure.restrict_eq_self_of_ae_mem ?_)
  have hAE : ∀ᵐ X : C(ℝ,ℝ) ∂planeHolderLifetimeMeasure.map Subtype.val,
      Tendsto X atBot atTop ∧ Tendsto X atTop atTop := by
    rw [planeHolderLifetimeMeasure_pushforward]
    exact ae_planeRadialWienerLaw_diverges hEscape
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable hAE

/-- The genuine joint lifetime law on the nonnegative, anchored, locally
Hölder and transient carrier, with its actual independent BES(3) marginal. -/
def originalPlaneTransientLifetimeLaw (hEscape : ClassicalRadialWienerEscapes) :
    ProbabilityMeasure PlaneSnakeTransientLifetime :=
  ⟨planeTransientLifetimeMeasure, by
    constructor
    have h : planeTransientLifetimeMeasure.map
        (fun X : PlaneSnakeTransientLifetime => X.val.val) = planeRadialWienerLaw.toMeasure := by
      rw [show (fun X : PlaneSnakeTransientLifetime => X.val.val) =
        (Subtype.val : PlaneSnakeHolderLifetime → C(ℝ,ℝ)) ∘ Subtype.val from rfl,
        ← Measure.map_map measurable_subtype_coe measurable_subtype_coe,
        planeTransientLifetimeMeasure_pushforward hEscape, planeHolderLifetimeMeasure_pushforward]
    have hm : Measurable (fun X : PlaneSnakeTransientLifetime => X.val.val) :=
      measurable_subtype_coe.comp measurable_subtype_coe
    calc
      _ = (planeTransientLifetimeMeasure.map
        (fun X : PlaneSnakeTransientLifetime => X.val.val)) univ := by
          rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
      _ = 1 := by rw [h, measure_univ]⟩

theorem originalPlaneTransientLifetimeLaw_map (hEscape : ClassicalRadialWienerEscapes) :
    (originalPlaneTransientLifetimeLaw hEscape).toMeasure.map (fun X => X.val.val) =
      planeRadialWienerLaw.toMeasure := by
  change planeTransientLifetimeMeasure.map (fun X => X.val.val) = _
  rw [show (fun X : PlaneSnakeTransientLifetime => X.val.val) =
    (Subtype.val : PlaneSnakeHolderLifetime → C(ℝ,ℝ)) ∘ Subtype.val from rfl,
    ← Measure.map_map measurable_subtype_coe measurable_subtype_coe,
    planeTransientLifetimeMeasure_pushforward hEscape, planeHolderLifetimeMeasure_pushforward]

/-- The proper native Brownian plane source now has the actual canonical
two-sided lifetime law and its own conditional Gaussian labels. -/
theorem exists_originalPlaneSnakeProperLaw (hEscape : ClassicalRadialWienerEscapes) :
    ∃ μ : ProbabilityMeasure NonnegativeProperPlanePaths,
      μ.toMeasure.map (fun p => p.val.val) =
        (planeSnakeLifetimeLabelLaw (originalPlaneTransientLifetimeLaw hEscape)).toMeasure.map
          (fun p => (p.1.val.val, p.2)) :=
  exists_planeSnakeProperLaw (originalPlaneTransientLifetimeLaw hEscape)

end WP.V5.Brownian.TangentCoding
