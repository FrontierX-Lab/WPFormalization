import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalKestenLabels
import Mathlib.MeasureTheory.Constructions.Pi

/-! The physical lengths and signed label increments of the genuine
regeneration blocks carry the exact independent Kesten law. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot hiding halfType
open Common RootCone SourceTail FixedCutProduct WP.V5.Brownian.BC.Geometry

/-- The joint original physical length and signed increment of a marked
black block, before any normalization or limiting operation. -/
def originalBlackKestenPhysicalSignature (d : BlackMutantRootSeed) : ℕ × ℝ :=
  (actualBlackMutantPhysicalEdgeLength d, actualBlackMutantPhysicalLabelIncrement d)

theorem measurable_originalBlackKestenPhysicalSignature :
    Measurable originalBlackKestenPhysicalSignature :=
  measurable_actualBlackMutantPhysicalEdgeLength.prodMk
    measurable_actualBlackMutantPhysicalLabelIncrement

/-- The true mass of the joint physical regeneration readout. -/
def originalBlackKestenPhysicalSignatureMeasure : Measure (ℕ × ℝ) :=
  blackMutantRootMeasure.map originalBlackKestenPhysicalSignature

instance : IsProbabilityMeasure originalBlackKestenPhysicalSignatureMeasure := by
  let _ := original_blackMutantRootMeasure_probability
  exact (Measure.isProbabilityMeasure_map_iff
    measurable_originalBlackKestenPhysicalSignature.aemeasurable).2 inferInstance

/-- Both physical observables survive the original first-cut
disintegration, independently of the remaining original trajectory. -/
theorem sourceTrajectoryLaw_map_originalBlackKestenPhysicalSignature (S : SourceFamily)
    (T : ClassicalSpineSource halfType) :
    (sourceTrajectoryLaw halfType T).map
      (fun ω => (originalBlackKestenPhysicalSignature (originalBlackKestenStep ω).1.1,
        (originalBlackKestenStep ω).2)) =
      originalBlackKestenPhysicalSignatureMeasure.prod
        (sourceTrajectoryLaw halfType (S halfType)) := by
  let ν := sourceTrajectoryLaw halfType (S halfType)
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr
      (S halfType).isProbability
  let _ := originalBlackKestenRootAndSides_probability
  let f := originalBlackKestenPhysicalSignature ∘
    (Prod.fst : OriginalBlackKestenDecoration → BlackMutantRootSeed)
  have hf : Measurable f := measurable_originalBlackKestenPhysicalSignature.comp measurable_fst
  change (sourceTrajectoryLaw halfType T).map (Prod.map f id ∘ originalBlackKestenStep) = _
  rw [← Measure.map_map (hf.prodMap measurable_id) measurable_originalBlackKestenStep,
    sourceTrajectoryLaw_map_originalBlackKestenStep S T,
    ← Measure.map_prod_map _ _ hf measurable_id,
    Measure.map_id]
  congr 1
  exact (Measure.map_map measurable_originalBlackKestenPhysicalSignature measurable_fst).symm.trans
    (congrArg (fun μ => μ.map originalBlackKestenPhysicalSignature)
      originalBlackKestenRootAndSides_map_fst)

private def signatureConsEquiv (n : ℕ) :
    ((ℕ × ℝ) × (Fin n → ℕ × ℝ)) ≃ᵐ (Fin (n + 1) → ℕ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℕ × ℝ) 0).symm

/-- The actual finite list of physical signatures, in the order the
original unmodified spine crosses its regeneration blocks. -/
def originalBlackKestenPhysicalSignatures :
    (n : ℕ) → OriginalBlackKestenPrefix n → (Fin n → ℕ × ℝ)
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, p => signatureConsEquiv n
      (originalBlackKestenPhysicalSignature p.1.1, originalBlackKestenPhysicalSignatures n p.2)

theorem measurable_originalBlackKestenPhysicalSignatures (n : ℕ) :
    Measurable (originalBlackKestenPhysicalSignatures n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (signatureConsEquiv n).measurable.comp
      ((measurable_originalBlackKestenPhysicalSignature.comp measurable_fst).prodMap ih)

private theorem signatureConsEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (signatureConsEquiv n)
      (originalBlackKestenPhysicalSignatureMeasure.prod
        (Measure.pi fun _ : Fin n => originalBlackKestenPhysicalSignatureMeasure))
      (Measure.pi fun _ : Fin (n + 1) => originalBlackKestenPhysicalSignatureMeasure) :=
  (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => originalBlackKestenPhysicalSignatureMeasure) 0).symm
      (MeasurableEquiv.piFinSuccAbove _ 0)

/-- The physically labelled length/signature sequence is genuinely
independent across the original successive regeneration blocks. -/
theorem originalBlackKestenPrefixMeasure_map_physicalSignatures (n : ℕ) :
    (originalBlackKestenPrefixMeasure n).map (originalBlackKestenPhysicalSignatures n) =
      Measure.pi (fun _ : Fin n => originalBlackKestenPhysicalSignatureMeasure) := by
  induction n with
  | zero =>
    change (Measure.dirac (() : Unit)).map
      (fun _ : Unit => fun i : Fin 0 => (Fin.elim0 i : ℕ × ℝ)) =
      Measure.pi (fun _ : Fin 0 => originalBlackKestenPhysicalSignatureMeasure)
    rw [Measure.map_dirac' measurable_const]
    exact (Measure.pi_of_empty _ _).symm
  | succ n ih =>
    let f := originalBlackKestenPhysicalSignature ∘
      (Prod.fst : OriginalBlackKestenDecoration → BlackMutantRootSeed)
    have hf : Measurable f := measurable_originalBlackKestenPhysicalSignature.comp measurable_fst
    have hf' : originalBlackKestenRootAndSides.map f =
        originalBlackKestenPhysicalSignatureMeasure := by
      rw [← Measure.map_map measurable_originalBlackKestenPhysicalSignature measurable_fst,
        originalBlackKestenRootAndSides_map_fst]
      rfl
    let _ := originalBlackKestenRootAndSides_probability
    let _ := originalBlackKestenPrefixMeasure_probability n
    change (originalBlackKestenRootAndSides.prod (originalBlackKestenPrefixMeasure n)).map
      (signatureConsEquiv n ∘ Prod.map f (originalBlackKestenPhysicalSignatures n)) = _
    rw [← Measure.map_map (signatureConsEquiv n).measurable
        (hf.prodMap (measurable_originalBlackKestenPhysicalSignatures n)),
      ← Measure.map_prod_map _ _ hf (measurable_originalBlackKestenPhysicalSignatures n),
      hf', ih, (signatureConsEquiv_measurePreserving n).map_eq]

/-- On the actual original half-type trajectory law, the full genuine
signature vector is independent of the actual continuing trajectory. -/
theorem sourceTrajectoryLaw_map_originalBlackKestenPhysicalSignatures (S : SourceFamily) (n : ℕ) :
    (sourceTrajectoryLaw halfType (S halfType)).map
      (fun ω => (originalBlackKestenPhysicalSignatures n (originalBlackKestenPrefixReadout n ω).1,
        (originalBlackKestenPrefixReadout n ω).2)) =
      (Measure.pi fun _ : Fin n => originalBlackKestenPhysicalSignatureMeasure).prod
        (sourceTrajectoryLaw halfType (S halfType)) := by
  let ν := sourceTrajectoryLaw halfType (S halfType)
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr
      (S halfType).isProbability
  let _ := originalBlackKestenPrefixMeasure_probability n
  have hf := measurable_originalBlackKestenPhysicalSignatures n
  change ν.map (Prod.map (originalBlackKestenPhysicalSignatures n) id ∘
    originalBlackKestenPrefixReadout n) = _
  rw [← Measure.map_map (hf.prodMap measurable_id) (measurable_originalBlackKestenPrefixReadout n),
    sourceTrajectoryLaw_map_originalBlackKestenPrefixReadout S n,
    ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id,
    originalBlackKestenPrefixMeasure_map_physicalSignatures]

end WP.V5.Brownian.BC.OrdinaryOffspring
