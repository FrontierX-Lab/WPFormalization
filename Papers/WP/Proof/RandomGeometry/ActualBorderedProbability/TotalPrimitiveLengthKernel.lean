import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.TotalPrimitiveLengthMeasure
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.OriginalWPPrimitiveLengthProcess
import Papers.WP.Proof.Local.BorderedSource.JointSource

/-! The actual jointly measurable fixed-face WP kernel for the physical
primitive length process uses the same normalization on each slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedWP

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  {S : ClassicalWPTypeSource B g n hs} {D : ClassicalBorderedTypeSource S} {Z : Set (Fin n)}

/-- The WP length-process kernel on the original varying-length face,
obtained by normalizing that face's actual WP slice kernel. -/
def JointBorderedTypeSource.primitiveLengthProcessKernel (J : JointBorderedTypeSource D Z) :
    Kernel (LengthFace n Z) (Measure ℝ) where
  toFun L := (((J.kernel L) univ)⁻¹ • J.kernel L).map
    (totalActualPrimitiveLengthMeasure S.referencePeripheral Z)
  measurable' := by
    refine (Measure.measurable_map _ (measurable_totalActualPrimitiveLengthMeasure
      S.referencePeripheral Z)).comp (Measure.measurable_of_measurable_coe _ ?_)
    intro U hU
    simp_rw [Measure.smul_apply, smul_eq_mul]
    exact ((J.kernel.measurable_coe MeasurableSet.univ).inv).mul (J.kernel.measurable_coe hU)

/-- Every kernel fibre is the normalized law of the same actual physical
length process on the corresponding fixed-length moduli space. -/
theorem JointBorderedTypeSource.primitiveLengthProcessKernel_at
    (J : JointBorderedTypeSource D Z) (L : LengthFace n Z) :
    let ν := D.family.measure L.val L.nonnegative
    J.primitiveLengthProcessKernel L = ((ν univ)⁻¹ • ν).map
      (actualPrimitiveLengthMeasure S.referencePeripheral L.val) := by
  intro ν
  let e := moduliSlice S.referencePeripheral L
  have he : Measurable e := measurable_moduliSlice S.referencePeripheral L
  let f := totalActualPrimitiveLengthMeasure S.referencePeripheral Z
  have hf : Measurable f := measurable_totalActualPrimitiveLengthMeasure S.referencePeripheral Z
  have hm : (ν.map e) univ = ν univ := by
    rw [Measure.map_apply he MeasurableSet.univ, preimage_univ]
  change (((ν.map e) univ)⁻¹ • ν.map e).map f = _
  rw [hm, ← Measure.map_smul _ he.aemeasurable, Measure.map_map hf he]
  congr 1
  funext x
  exact totalActualPrimitiveLengthMeasure_moduliSlice S.referencePeripheral Z L x

/-- The varying-length kernel reads the same normalized original WP
measure at every boundary parameter in the specified face. -/
theorem JointBorderedTypeSource.primitiveLengthProcessKernel_at_original
    (J : JointBorderedTypeSource D Z) (L : LengthFace n Z) :
    let ν := G.wpMeasure g n L.val
    J.primitiveLengthProcessKernel L = ((ν univ)⁻¹ • ν).map
      (originalWPPrimitiveLengthProcess D L.val L.nonnegative) :=
  (J.primitiveLengthProcessKernel_at L).trans
    (actual_original_wp_primitive_length_process_probability D L.val L.nonnegative).2.symm

instance JointBorderedTypeSource.primitiveLengthProcessKernel_markov
    (J : JointBorderedTypeSource D Z) : IsMarkovKernel J.primitiveLengthProcessKernel := by
  constructor
  intro L
  rw [J.primitiveLengthProcessKernel_at L]
  exact actual_primitive_length_process_probability S.referencePeripheral L.val
    (D.family.charts L.val L.nonnegative) (D.family.finite L.val L.nonnegative)

end WP.V5.Local.BorderedSource
