import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRootOrder
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.MeasureKernels

/-! The actual independent-child law in the physical boundary order,
retaining the original angular coordinates of the root. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

attribute [local instance] ordinaryRootBlackSlotFintype

/-- The actual original root patch and complete black children arranged in
its own boundary order. -/
abbrev OrdinaryOrderedRootForest := Σ p : OrdinaryRootTag,
  Coordinates p.1 × (Fin (ordinaryRootBlackOrder p).length → FiniteTree)

private def ordinaryOrderChildren (p : OrdinaryRootTag)
    (y : OrdinaryRootBlackSlot p.1 p.2 → FiniteTree) :
    Fin (ordinaryRootBlackOrder p).length → FiniteTree :=
  fun i => y (ordinaryRootBlackOrderEquiv p i)

private theorem measurable_ordinaryOrderChildren (p : OrdinaryRootTag) :
    Measurable (ordinaryOrderChildren p) :=
  Measurable.of_eval fun i => measurable_pi_apply (ordinaryRootBlackOrderEquiv p i)

/-- Reindex the true root children, keeping the actual root coordinates. -/
def ordinaryOrderRootForest (root : OrdinaryRootForest) : OrdinaryOrderedRootForest :=
  ⟨root.1, root.2.1, ordinaryOrderChildren root.1 root.2.2⟩

theorem measurable_ordinaryOrderRootForest : Measurable ordinaryOrderRootForest := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  have hInc : Measurable (Sigma.mk p : _ → OrdinaryOrderedRootForest) :=
    WP.V5.BC.measurable_sigma_inclusion p
  exact hInc.comp (measurable_id.prodMap (measurable_ordinaryOrderChildren p))

/-- The joint law of one true root tag, root angles, and its independently
sampled complete children in their physical order. -/
def ordinaryOrderedRootJointComponent (p : OrdinaryRootTag) : Measure OrdinaryOrderedRootForest :=
  let b := ordinaryRootTagPatch p
  ((patchWeight b • patchCellMeasure b).prod
    (Measure.pi fun _ : Fin (ordinaryRootBlackOrder p).length =>
      criticalTreeMeasure (Real.pi / 2))).map (Sigma.mk p)

/-- The original root component becomes the actual ordered product law. -/
theorem ordinaryRootJointComponent_map_ordered (p : OrdinaryRootTag) :
    (ordinaryRootJointComponent p).map ordinaryOrderRootForest =
      ordinaryOrderedRootJointComponent p := by
  let b := ordinaryRootTagPatch p
  let μ : Measure (Coordinates p.1) := patchWeight b • patchCellMeasure b
  let ν := Measure.pi fun _ : OrdinaryRootBlackSlot p.1 p.2 => criticalTreeMeasure (Real.pi / 2)
  let order := Prod.map (id : Coordinates p.1 → Coordinates p.1) (ordinaryOrderChildren p)
  let : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let : SFinite μ := inferInstanceAs (SFinite (patchWeight b • patchCellMeasure b))
  have hInc : Measurable (Sigma.mk p : _ → OrdinaryRootForest) :=
    WP.V5.BC.measurable_sigma_inclusion p
  have hOrd : Measurable order := measurable_id.prodMap (measurable_ordinaryOrderChildren p)
  have hOut : Measurable (Sigma.mk p : _ → OrdinaryOrderedRootForest) :=
    WP.V5.BC.measurable_sigma_inclusion p
  change ((μ.prod ν).map (Sigma.mk p)).map ordinaryOrderRootForest = _
  rw [Measure.map_map measurable_ordinaryOrderRootForest hInc]
  change (μ.prod ν).map ((Sigma.mk p : _ → OrdinaryOrderedRootForest) ∘ order) = _
  have hKids : ν.map (ordinaryOrderChildren p) =
      Measure.pi (fun _ : Fin (ordinaryRootBlackOrder p).length =>
        criticalTreeMeasure (Real.pi / 2)) := ordinaryRootBlackOrder_product_law p
  rw [← Measure.map_map hOut hOrd, ← Measure.map_prod_map μ ν measurable_id
    (measurable_ordinaryOrderChildren p), Measure.map_id, hKids]
  rfl

/-- The unchanged original critical angular law with its original root
coordinates and physically ordered complete subtrees. -/
theorem ordinaryCriticalHalf_map_orderedRootReadout :
    (criticalTreeMeasure (Real.pi / 2)).map (ordinaryOrderRootForest ∘ ordinaryRootReadout) =
      Measure.sum ordinaryOrderedRootJointComponent := by
  rw [← Measure.map_map measurable_ordinaryOrderRootForest measurable_ordinaryRootReadout,
    ordinaryCriticalHalf_map_rootReadout,
    Measure.map_sum measurable_ordinaryOrderRootForest.aemeasurable]
  simp_rw [ordinaryRootJointComponent_map_ordered]

end WP.V5.Brownian.BC.OrdinaryOffspring
