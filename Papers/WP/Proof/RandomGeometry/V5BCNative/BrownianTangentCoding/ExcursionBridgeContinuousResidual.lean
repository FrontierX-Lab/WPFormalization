import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ExcursionBridgeFlatInnovation
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Independence of the innovation and the same residual as a continuous
path on the two original intervals, using their evaluation sigma-algebra. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped NNReal

namespace WP.V5.Brownian.TangentCoding

private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev ResidualTime (a b c : ℝ≥0) := Iic a ⊕ Icc b c

/-- The original bridge residual in the Borel space of continuous paths. -/
def continuousFlatBridgeResidual (a b c d : ℝ≥0) (w : WienerPath) :
    C(ResidualTime a b c, ℝ) := by
  refine ⟨flatBridgeResidual a b c d w, ?_⟩
  apply continuous_sum_dom.mpr
  constructor
  · change Continuous (fun t : Iic a =>
      w t.val - (t.val : ℝ) * w 1 - 0 * flatBridgeInnovation a b c d w)
    fun_prop
  · change Continuous (fun t : Icc b c =>
      w t.val - (t.val : ℝ) * w 1 - 1 * flatBridgeInnovation a b c d w)
    fun_prop

private theorem flatBridgeResidualTime_compactSpace (a b c : ℝ≥0) :
    CompactSpace (ResidualTime a b c) := by
  let _ : CompactSpace (Iic a) := isCompact_iff_compactSpace.mp (by
    rw [show Iic a = Icc 0 a by ext x; simp [zero_le]]
    exact isCompact_Icc)
  let _ : CompactSpace (Icc b c) := isCompact_iff_compactSpace.mp isCompact_Icc
  infer_instance

theorem measurable_continuousFlatBridgeResidual (a b c d : ℝ≥0) :
    Measurable (continuousFlatBridgeResidual a b c d) := by
  let _ : CompactSpace (ResidualTime a b c) := flatBridgeResidualTime_compactSpace a b c
  apply ContinuousMap.measurable_iff_eval.mpr
  rintro (t | t)
  · change Measurable (fun w : WienerPath =>
      w t.val - (t.val : ℝ) * w 1 - 0 * flatBridgeInnovation a b c d w)
    unfold flatBridgeInnovation
    fun_prop
  · change Measurable (fun w : WienerPath =>
      w t.val - (t.val : ℝ) * w 1 - 1 * flatBridgeInnovation a b c d w)
    unfold flatBridgeInnovation
    fun_prop

/-- No extra conditioning is needed to use the independent residual as a
continuous path. The Borel structure is determined by the same evaluations. -/
theorem flatBridgeInnovation_indep_continuousFlatBridgeResidual {a b c d : ℝ≥0}
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hd : d ≤ 1) :
    IndepFun (flatBridgeInnovation a b c d) (continuousFlatBridgeResidual a b c d)
      standardWienerPathLaw.toMeasure := by
  let T := ResidualTime a b c
  let _ : CompactSpace T := flatBridgeResidualTime_compactSpace a b c
  let R := continuousFlatBridgeResidual a b c d
  let E (f : C(T, ℝ)) : T → ℝ := f
  have hE : Measurable E :=
    measurable_pi_iff.mpr fun t => ContinuousMap.measurable_eval t
  have hEq : MeasurableSpace.comap E inferInstance = (inferInstance : MeasurableSpace C(T, ℝ)) := by
    apply le_antisymm hE.comap_le
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun t => ?_
    change MeasurableSpace.comap ((fun f : T → ℝ => f t) ∘ E) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le
  have hRaw := flatBridgeInnovation_indep_flatBridgeResidual hab hbc hcd hd
  change IndepFun (flatBridgeInnovation a b c d) (E ∘ R) _ at hRaw
  rw [IndepFun_iff_Indep] at hRaw ⊢
  rw [← MeasurableSpace.comap_comp, hEq] at hRaw
  exact hRaw

end WP.V5.Brownian.TangentCoding
