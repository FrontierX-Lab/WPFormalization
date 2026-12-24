import Papers.WP.Proof.Local.TupleIntegral.FrameConfiguration
import Papers.WP.Proof.Local.UniformPrimitive.CanonicalBridge
import Mathlib

/-! Ordinary standard-Borel structure of the ACTUAL PSL topology and the
proved uniform window bound applied to every actual root frame. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory TopologicalSpace
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.TupleIntegral
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial

/-- Local compactness makes the actual right uniformity complete. Its
countable uniform basis follows from second countability at the identity. -/
theorem psl_polish : PolishSpace PSL2 := by
  let := IsTopologicalGroup.rightUniformSpace PSL2
  let : IsRightUniformGroup PSL2 := { uniformity_eq := rfl }
  let : CompleteSpace PSL2 := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace PSL2
  have : (uniformity PSL2).IsCountablyGenerated := by
    rw [IsRightUniformGroup.uniformity_eq]
    infer_instance
  have : MetrizableSpace PSL2 := inferInstance
  have : IsCompletelyMetrizableSpace PSL2 := inferInstance
  have : SeparableSpace PSL2 := inferInstance
  infer_instance

instance psl_standardBorel : StandardBorelSpace PSL2 := by
  let := psl_polish
  infer_instance

theorem countingMeasure_univ {alpha : Type*} [MeasurableSpace alpha]
    (q : Configuration alpha) : q.countingMeasure univ = (q.atoms.card : ℝ≥0∞) := by
  simp [Configuration.countingMeasure]

theorem measurableSet_configuration_cap {alpha : Type*} [MeasurableSpace alpha] (M : ℕ) :
    MeasurableSet {q : Configuration alpha | q.atoms.card ≤ M} := by
  have he : {q : Configuration alpha | q.atoms.card ≤ M} =
      {q | q.countingMeasure univ ≤ (M : ℝ≥0∞)} := by
    ext q
    simp only [Set.mem_ofPred_eq, countingMeasure_univ]
    norm_cast
  rw [he]
  exact measurableSet_le
    ((Measure.measurable_coe MeasurableSet.univ).comp ExpectedProof.measurable_countingMeasure)
    measurable_const

/-- One source-window cap works for EVERY actual discrete torsion-free
surface and EVERY frame, before any WP probability is introduced. -/
theorem frameConfiguration_uniform_cap (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℕ, ∀ (Gamma : SurfaceGroup) (fr : FrameBundle Gamma),
      (frameConfiguration Gamma R fr).atoms.card ≤ M := by
  obtain ⟨M, hM⟩ := UniformPrimitiveProof.uniform_primitive_card_bound R hR
  refine ⟨M, ?_⟩
  intro Gamma fr
  refine Quotient.inductionOn fr ?_
  intro h
  have hb := (hM (reframedSurface Gamma h).val.group inferInstance
    (reframedSurface Gamma h).property.2).2
  change (primitiveConfigurationExact (reframedSurface Gamma h) R).atoms.card ≤ M
  change (BallBorel.finite_primitiveWindow (reframedSurface Gamma h).val.group R).toFinset.card ≤ M
  rw [← Set.ncard_eq_toFinset_card _
    (BallBorel.finite_primitiveWindow (reframedSurface Gamma h).val.group R)]
  exact hb

end WP.V5.Local.TupleIntegral
