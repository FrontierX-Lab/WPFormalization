import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairCoreKernel
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Weighted Borel counting of the one-curve full-core test. The sum uses
one actual unoriented primitive representative and the original physical
repetition weight, including signed Borel tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.AllFaceOrbital

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordLines
open WP.V5.Local.SamplingCounting WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.AxisIntersection WP.V5.ActualCutFibres WP.V5.NSSecond

abbrev CorePrimitiveParameter := CoreGroup × PSL2

/-- The literal primitive, axial, once-per-orientation-pair, short-class test. -/
def nativePrimitiveShort (T : ℝ) : Set CorePrimitiveParameter :=
  {p | IsPrimitiveIn p.1.val.val.group p.2 ∧ IsAxial p.2 ∧
    canonicalDeckRepresentative p.1.val p.2 ∧ pslWaistLength p.2 ≤ T}

theorem measurableSet_nativePrimitiveShort (T : ℝ) :
    MeasurableSet (nativePrimitiveShort T) := by
  have hS : Measurable (fun p : CorePrimitiveParameter => (p.1.val,p.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  exact (measurableSet_primitiveRelation.preimage hS).inter
    ((measurableSet_isAxial.preimage measurable_snd).inter
      ((measurableSet_canonicalDeckRepresentative.preimage hS).inter
        (measurableSet_le (measurable_pslWaistLength.comp measurable_snd) measurable_const)))

def nativeFullCorePrimitiveShort (T : ℝ) : Set CorePrimitiveParameter :=
  {p | p ∈ nativePrimitiveShort T ∧
    componentCoreFull p.1.val (exactAxisWords (fun _ : Fin 1 => p.2))}

/-- Fullness of the actual convex hull of this one projected closed
geodesic is a Borel condition on the fixed marked core parameter. -/
theorem measurableSet_nativeFullCorePrimitiveShort (T : ℝ) :
    MeasurableSet (nativeFullCorePrimitiveShort T) := by
  let E := nativePrimitiveShort T
  have hE : MeasurableSet E := measurableSet_nativePrimitiveShort T
  have hGroup : Measurable (fun p : E => p.val.1.val) :=
    (measurable_subtype_coe.comp measurable_fst).comp measurable_subtype_coe
  have hAxes : Measurable (fun (p : E) (_ : Fin 1) => p.val.2) :=
    measurable_pi_iff.mpr (fun _ => measurable_snd.comp measurable_subtype_coe)
  have hF := measurableSet_componentCoreFull_exactAxes _ hGroup _ hAxes
    (fun p _ => p.property.1.1) (fun p _ => p.property.2.1) (fun p => p.val.1.property)
  have hImage := (MeasurableEmbedding.subtype_coe hE).measurableSet_image.mpr hF
  convert hImage using 1
  ext p
  constructor
  · rintro ⟨hp,hFull⟩
    exact ⟨⟨p,hp⟩,hFull,rfl⟩
  · rintro ⟨q,hFull,rfl⟩
    exact ⟨q.property,hFull⟩

/-- Signed repetition sum against the genuine group-counting kernel. -/
def nativeFullCoreSingletonOrbital (f : ℝ → ℝ) (T : ℝ) (Γ : CoreGroup) : ℝ :=
  ∫ a, (nativeFullCorePrimitiveShort T).indicator
    (fun p => weightAtLength f T (pslWaistLength p.2)) (Γ,a)
    ∂subgroupCounting Γ.val.val

theorem measurable_nativeFullCoreSingletonOrbital (f : ℝ → ℝ) (hf : Measurable f) (T : ℝ) :
    Measurable (nativeFullCoreSingletonOrbital f T) := by
  have hW : Measurable (fun p : CorePrimitiveParameter => weightAtLength f T (pslWaistLength p.2)) :=
    (measurable_weightAtLength f hf T).comp (measurable_pslWaistLength.comp measurable_snd)
  have hI := (hW.indicator (measurableSet_nativeFullCorePrimitiveShort T)).stronglyMeasurable
  exact (hI.integral_kernel_prod_right' (κ := subgroupCountingKernel.comap Subtype.val
    measurable_subtype_coe)).measurable

end WP.V5.AllFaceOrbital
