import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.FiniteReadout
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Conditional natural-area rooting on the actual duration-one quotient.
The random law of the lifetime and label paths can be chosen independently
of this deterministic kernel. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.MeasuredReroot

open Set MeasureTheory ProbabilityTheory WP.V5.MeasuredGeometry
open WP.V5.MeasuredGeometry.CompactProper WP.V5.Brownian.TangentCoding
open scoped unitInterval ProbabilityTheory

/-- Resample the root on the same complete quotient carrying the original
probability obtained from its full unit contour. -/
def measuredUnitSphereAtPoint (w : LifetimeLabelPaths) (x : FiniteCodeSpace 1 w.1 w.2) :
    CompactPointedMeasured :=
  let : CompactSpace (FiniteCodeSpace 1 w.1 w.2) :=
    (finiteCodePointedMeasured 1 zero_le_one w.1 w.2 w.2.continuous).compact
  compactProbabilityCarrier x (unitTimeProbability.map (unitContourProjection w))

theorem measurable_measuredUnitSphereAtPoint (w : LifetimeLabelPaths) :
    Measurable (fun x => toCompactGHP (measuredUnitSphereAtPoint w x)) := by
  let : MetricSpace CompactGHP := compactClassMetric
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous.measurable
  let X := measuredUnitSphereAtPoint w x
  let Y := measuredUnitSphereAtPoint w y
  let e : X ≃ᵢ Y := IsometryEquiv.refl _
  have hMass : Measure.map e X.measure = Y.measure := Measure.map_id
  have h := compact_ghp_le_root_dist_of_measured_isometry X Y e hMass
  simp only [NNReal.coe_one, one_mul]
  change compactGHPDistance (toCompactGHP X) (toCompactGHP Y) ≤ dist (e X.root) Y.root
  exact (CompactGHPQuotient.representative_inf_eq X Y).trans_le h

private def readSphere (p : LifetimeLabelPaths × I) : CompactGHP := measuredUnitSphereAt p.1 p.2

private theorem measurable_readSphere : Measurable readSphere := measurable_measuredUnitSphereAt

/-- First sample the actual contour time independently and then read the
measured quotient with that root. This kernel is Borel in both paths. -/
def unitSphereAreaRootKernel : Kernel LifetimeLabelPaths CompactGHP :=
  (Kernel.id ×ₖ Kernel.const LifetimeLabelPaths (volume : Measure I)).map readSphere

instance : IsMarkovKernel unitSphereAreaRootKernel :=
  Kernel.IsMarkovKernel.map _ measurable_readSphere

theorem unitSphereAreaRootKernel_apply (w : LifetimeLabelPaths) :
    unitSphereAreaRootKernel w = (volume : Measure I).map (measuredUnitSphereAt w) := by
  let K : Kernel LifetimeLabelPaths (LifetimeLabelPaths × I) :=
    Kernel.id ×ₖ Kernel.const LifetimeLabelPaths (volume : Measure I)
  have hK : K w = (volume : Measure I).map (Prod.mk w) := by
    ext S hS
    calc
      K w S = (volume : Measure I) (Prod.mk w ⁻¹' S) :=
        Kernel.id_prod_apply' (Kernel.const LifetimeLabelPaths (volume : Measure I)) w hS
      _ = _ := (Measure.map_apply measurable_prodMk_left hS).symm
  calc
    unitSphereAreaRootKernel w = (K w).map readSphere :=
      Kernel.map_apply K measurable_readSphere w
    _ = ((volume : Measure I).map (Prod.mk w)).map readSphere := congrArg (fun μ => μ.map readSphere) hK
    _ = (volume : Measure I).map (measuredUnitSphereAt w) :=
      Measure.map_map measurable_readSphere measurable_prodMk_left

/-- Conditional on the original paths, the point root has exactly full
natural quotient area. The measured class uses both that actual point
and the same original natural area measure on the entire quotient. -/
theorem unitSphereAreaRootKernel_actual_area (w : LifetimeLabelPaths) :
    unitSphereAreaRootKernel w =
      (finiteCodeVolume 1 zero_le_one w.1 w.2).map (fun x => toCompactGHP (measuredUnitSphereAtPoint w x)) := by
  rw [unitSphereAreaRootKernel_apply, ← unitContourProjection_area w,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_measuredUnitSphereAtPoint w) (continuous_unitContourProjection w).measurable]
  rfl

private theorem compProd_read_product {A B X : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
    (P : Measure A) [SFinite P] (μ : Measure B) [SFinite μ]
    (f : A × B → X) (hf : Measurable f) :
    P ⊗ₘ ((Kernel.id ×ₖ Kernel.const A μ).map f) =
      (P.prod μ).map (fun p => (p.1,f p)) := by
  have hPair : Measurable (fun p : A × B => (p.1,f p)) := measurable_fst.prodMk hf
  ext S hS
  rw [Measure.compProd_apply hS, Measure.map_apply hPair hS, Measure.prod_apply (hPair hS)]
  apply lintegral_congr
  intro a
  have hSec : MeasurableSet (Prod.mk a ⁻¹' S) := measurable_prodMk_left hS
  rw [Kernel.map_apply _ hf, Measure.map_apply hf hSec,
    Kernel.id_prod_apply' _ _ (hf hSec), Kernel.const_apply]
  rfl

/-- The code itself is retained in the joint law. In particular this
constructs a conditional natural-area root for any prescribed law of the
actual lifetime and label paths. -/
theorem unitSphereAreaRootKernel_joint (μ : Measure LifetimeLabelPaths) [IsProbabilityMeasure μ] :
    μ ⊗ₘ unitSphereAreaRootKernel =
      (μ.prod (volume : Measure I)).map (fun p => (p.1, measuredUnitSphereAt p.1 p.2)) :=
  compProd_read_product μ (volume : Measure I) readSphere measurable_readSphere

end WP.V5.Brownian.MeasuredReroot
