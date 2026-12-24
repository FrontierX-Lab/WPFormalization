import Papers.WP.Proof.Probability.OriginalRadialPositiveBridge
import Papers.WP.Proof.Probability.OriginalWienerBridgeThreshold
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! The literal scalar positive bridge as a Borel kernel jointly in its
two physical endpoint heights. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

private abbrev Path (T : ℝ≥0) := C(Iic T,ℝ)

private abbrev W := standardWienerPathLaw.toMeasure

private def attachBridge (T : ℝ≥0) (p : (ℝ × ℝ) × Path T) : Path T :=
  attachScalarBridgeEndpoints T p.1.1 (p.1.2,p.2)

private theorem measurable_attachBridge (T : ℝ≥0) : Measurable (attachBridge T) := by
  let _ : CompactSpace (Iic T) := compact_wienerTime T
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun p : (ℝ × ℝ) × Path T =>
    p.1.1+((t.val:ℝ)/(T:ℝ))*(p.1.2-p.1.1)+p.2 t)
  exact (measurable_fst.fst.add
    (measurable_const.mul (measurable_fst.snd.sub measurable_fst.fst))).add
      ((ContinuousMap.measurable_eval t).comp measurable_snd)

private def jointPositiveBridgeEvent (T : ℝ≥0) : Set ((ℝ × ℝ) × Path T) :=
  {p | p.2 ∈ bridgeAboveZero T p.1.1 p.1.2}

private theorem measurableSet_jointPositiveBridgeEvent (T : ℝ≥0) :
    MeasurableSet (jointPositiveBridgeEvent T) := by
  have hEq : jointPositiveBridgeEvent T = ⋂ t : Iic T, {p : (ℝ × ℝ) × Path T |
      0 ≤ p.1.1+((t.val:ℝ)/(T:ℝ))*(p.1.2-p.1.1)+p.2 t} := by
    ext p
    simp [jointPositiveBridgeEvent,bridgeAboveZero]
  rw [hEq]
  exact (isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)).measurableSet

private def positiveBridgeMeasure (T : ℝ≥0) (p : ℝ × ℝ) : Measure (Path T) :=
  (ProbabilityTheory.cond (W.map (wienerCompactBridge T)) (bridgeAboveZero T p.1 p.2)).map
    (fun g => attachBridge T (p,g))

private theorem measurable_positiveBridgeMeasure (T : ℝ≥0) :
    Measurable (positiveBridgeMeasure T) := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  let ν := W.map (wienerCompactBridge T)
  let S := jointPositiveBridgeEvent T
  let R := S ∩ attachBridge T ⁻¹' E
  have hS : MeasurableSet S := measurableSet_jointPositiveBridgeEvent T
  have hA : Measurable (attachBridge T) := measurable_attachBridge T
  have hR : MeasurableSet R := hS.inter (hA hE)
  have he : (fun p => positiveBridgeMeasure T p E) =
      fun p => (ν (Prod.mk p ⁻¹' S))⁻¹ * ν (Prod.mk p ⁻¹' R) := by
    funext p
    have hm : Measurable (fun g => attachBridge T (p,g)) := hA.comp measurable_prodMk_left
    unfold positiveBridgeMeasure
    rw [Measure.map_apply hm hE, ProbabilityTheory.cond_apply' (hm hE)]
    rfl
  rw [he]
  exact (measurable_measure_prodMk_left hS).inv.mul (measurable_measure_prodMk_left hR)

/-- The path-valued Borel kernel of the literal scalar Brownian bridge,
conditioned to survive at zero and with both endpoints reattached. -/
def originalPositiveBridgeKernel (T : ℝ≥0) : Kernel (ℝ × ℝ) (Path T) :=
  ⟨positiveBridgeMeasure T,measurable_positiveBridgeMeasure T⟩

theorem originalPositiveBridgeKernel_lintegral (T : ℝ≥0) (x y : ℝ)
    (f : Path T → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ g, f g ∂originalPositiveBridgeKernel T (x,y)) =
      ∫⁻ g, f (attachScalarBridgeEndpoints T x (y,g))
        ∂ProbabilityTheory.cond (W.map (wienerCompactBridge T)) (bridgeAboveZero T x y) := by
  have h : Measurable (fun g => attachScalarBridgeEndpoints T x (y,g)) :=
    (measurable_attachScalarBridgeEndpoints T x).comp measurable_prodMk_left
  exact lintegral_map hf h

theorem originalPositiveBridgeKernel_isProbabilityMeasure (T : ℝ≥0) (hT : 0 < T)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    IsProbabilityMeasure (originalPositiveBridgeKernel T (x,y)) := by
  let A := bridgeAboveZero T x y
  let ν := W.map (wienerCompactBridge T)
  let F (g : Path T) := attachScalarBridgeEndpoints T x (y,g)
  have hF : Measurable F :=
    (measurable_attachScalarBridgeEndpoints T x).comp measurable_prodMk_left
  have hv := wienerCompactBridge_positive_survival T hT x y hx hy
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond ν A) := cond_isProbabilityMeasure hv.ne'
  change IsProbabilityMeasure ((ProbabilityTheory.cond ν A).map F)
  exact (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance


private theorem isZeroOrProbability_originalPositiveBridge (T : ℝ≥0) (x y : ℝ) :
    ProbabilityTheory.cond (W.map (wienerCompactBridge T)) (bridgeAboveZero T x y) = 0 ∨
      IsProbabilityMeasure
        (ProbabilityTheory.cond (W.map (wienerCompactBridge T)) (bridgeAboveZero T x y)) := by
  let ν := W.map (wienerCompactBridge T)
  let A := bridgeAboveZero T x y
  by_cases h : ν A = 0
  · left
    change ProbabilityTheory.cond ν A = 0
    rw [ProbabilityTheory.cond,Measure.restrict_eq_zero.mpr h,smul_zero]
  · exact Or.inr (cond_isProbabilityMeasure h)

instance originalPositiveBridgeKernel_isFinite (T : ℝ≥0) :
    IsFiniteKernel (originalPositiveBridgeKernel T) := by
  refine ⟨1,ENNReal.one_lt_top,?_⟩
  rintro ⟨x,y⟩
  let F (g : Path T) := attachScalarBridgeEndpoints T x (y,g)
  let M := ProbabilityTheory.cond (W.map (wienerCompactBridge T)) (bridgeAboveZero T x y)
  have hF : Measurable F :=
    (measurable_attachScalarBridgeEndpoints T x).comp measurable_prodMk_left
  change (M.map F) univ ≤ 1
  rw [Measure.map_apply hF MeasurableSet.univ,preimage_univ]
  rcases isZeroOrProbability_originalPositiveBridge T x y with h | h
  · change M = 0 at h
    rw [h]
    simp
  · exact h.measure_univ.le

/-- Integrating a test against the positive bridge twice gives the same
conditional expectation, including the zero-mass endpoint cases. -/
theorem originalPositiveBridgeKernel_lintegral_constant (T : ℝ≥0) (x y : ℝ)
    (f : Path T → ℝ≥0∞) (hf : Measurable f) :
    let M := ProbabilityTheory.cond (W.map (wienerCompactBridge T)) (bridgeAboveZero T x y)
    (∫⁻ _g, (∫⁻ b, f b ∂originalPositiveBridgeKernel T (x,y)) ∂M) =
      ∫⁻ g, f (attachScalarBridgeEndpoints T x (y,g)) ∂M := by
  intro M
  rw [originalPositiveBridgeKernel_lintegral T x y f hf]
  rcases isZeroOrProbability_originalPositiveBridge T x y with h | h
  · change M = 0 at h
    rw [h]
    simp
  · let _ : IsProbabilityMeasure M := h
    rw [lintegral_const,measure_univ,mul_one]

end WP.Probability.Wiener
