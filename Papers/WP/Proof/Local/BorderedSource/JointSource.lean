import Papers.WP.Proof.Local.BorderedSource.TotalFaces
import Mathlib.Probability.Kernel.Basic

/-! Coherent ordinary FN/measurability on one fixed zero-pattern face. No
cross-face continuity is asserted. Kernels are DEFINED from literal fixed
slice WP measures; they are not free fields carrying a desired estimate. -/
noncomputable section
set_option autoImplicit false
universe u v w
open Set MeasureTheory
namespace WP.V5.Local.BorderedSource
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.External
open WP.External.HyperbolicPacking

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc}
  {g n : ℕ} {hs : WP.Stable g n} {S : ClassicalWPTypeSource B0 g n hs}

/-- Ordinary joint-coordinate/whole-measure regularity, not a constructed
instance or a theorem about arbitrary weak G. The global chart is tied to
EVERY actual marked slice and its SAME physical FN coordinates. -/
structure JointBorderedTypeSource (D : ClassicalBorderedTypeSource S) (Z : Set (Fin n)) where
  chart : TotalMarkedClass S.referencePeripheral Z ≃ᵐ LengthFace n Z × PositiveFNDomain g n
  chart_slice : ∀ (L : LengthFace n Z) (X : BorderedWP.MarkedClass S.referencePeripheral L.val),
    chart (markedSlice S.referencePeripheral L X)=
      (L,(D.family.coordinates L.val L.nonnegative).chart X)
  measure_measurable : Measurable (fun L : LengthFace n Z =>
    (D.family.measure L.val L.nonnegative).map (moduliSlice S.referencePeripheral L))

/-- Literal WP slice measures on the actual total moduli quotient. -/
def JointBorderedTypeSource.kernel {D : ClassicalBorderedTypeSource S} {Z : Set (Fin n)}
    (J : JointBorderedTypeSource D Z) :
    ProbabilityTheory.Kernel (LengthFace n Z) (TotalModuli S.referencePeripheral Z) where
  toFun L := (D.family.measure L.val L.nonnegative).map (moduliSlice S.referencePeripheral L)
  measurable' := J.measure_measurable

lemma JointBorderedTypeSource.kernel_at {D : ClassicalBorderedTypeSource S} {Z : Set (Fin n)}
    (J : JointBorderedTypeSource D Z) (L : LengthFace n Z) :
    J.kernel L=(D.family.measure L.val L.nonnegative).map (moduliSlice S.referencePeripheral L) := rfl

/-- Duplicated edge-side lengths are PARAMETER PRECOMPOSITION. This does not
restrict the ambient dL measure to a lower-dimensional diagonal. Independent
physical edge variables and their Jacobian remain the original ones. -/
def JointBorderedTypeSource.precompose {D : ClassicalBorderedTypeSource S} {Z : Set (Fin n)}
    (J : JointBorderedTypeSource D Z) {α : Type*} [MeasurableSpace α]
    (f : α→LengthFace n Z) (hf : Measurable f) :
    ProbabilityTheory.Kernel α (TotalModuli S.referencePeripheral Z) where
  toFun x := J.kernel (f x)
  measurable' := J.kernel.measurable.comp hf

lemma JointBorderedTypeSource.precompose_at {D : ClassicalBorderedTypeSource S} {Z : Set (Fin n)}
    (J : JointBorderedTypeSource D Z) {α : Type*} [MeasurableSpace α]
    (f : α→LengthFace n Z) (hf : Measurable f) (x : α) :
    J.precompose f hf x=
      (D.family.measure (f x).val (f x).nonnegative).map (moduliSlice S.referencePeripheral (f x)) := rfl

end WP.V5.Local.BorderedSource
