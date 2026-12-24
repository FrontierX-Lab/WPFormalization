import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRootReadout

/-! The unconditioned ordinary tree has the exact native root patch law,
with all complete black side trees sampled independently given the root. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

private def rootTag (a : OrdinaryFiniteGraftShape) : OrdinaryRootTag := ⟨a.skeleton, a.red⟩

private def ordinaryRootReadoutFibreMeasure (t : Shape) (a : OrdinaryFiniteGraftIndex t) :
    Measure OrdinaryRootForest :=
  (ordinaryHalfShapeCoefficient t •
    (WP.V5.BC.angleVolume t).restrict (ordinaryFiniteGraftFibre t a)).map
      (ordinaryRootReadoutAt t a)

private theorem ordinaryHalfShapeComponent_map_ordinaryRootReadout (t : Shape) :
    (ordinaryHalfShapeComponent t).map ordinaryRootReadout =
      Measure.sum (ordinaryRootReadoutFibreMeasure t) := by
  have hIncl : Measurable (Sigma.mk t : Coordinates t → FiniteTree) :=
    WP.V5.BC.measurable_sigma_inclusion t
  have hRead := measurable_ordinaryRootReadout
  ext E hE
  rw [Measure.map_apply hRead hE, ordinaryHalfShapeComponent, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hIncl (hRead hE), ordinaryFiniteGraftFibre_sum, Measure.sum_apply _
      (hIncl (hRead hE)), ← ENNReal.tsum_mul_left, Measure.sum_apply _ hE]
  apply tsum_congr
  intro a
  let μ := (WP.V5.BC.angleVolume t).restrict (ordinaryFiniteGraftFibre t a)
  have hMap := measurable_ordinaryRootReadoutAt t a
  have hAE : ordinaryRootReadout ∘ Sigma.mk t =ᵐ[μ] ordinaryRootReadoutAt t a := by
    filter_upwards [ae_restrict_mem (measurableSet_ordinaryFiniteGraftFibre t a)] with x hx
    exact ordinaryRootReadout_eq_on_fibre t a x hx
  change ordinaryHalfShapeCoefficient t * μ ((ordinaryRootReadout ∘ Sigma.mk t) ⁻¹' E) = _
  unfold ordinaryRootReadoutFibreMeasure
  rw [Measure.map_apply hMap hE, Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [← Measure.map_apply (hRead.comp hIncl) hE, ← Measure.map_apply hMap hE,
    Measure.map_congr hAE]

private def allOriginalGrafts :
    (Σ t : Shape, OrdinaryFiniteGraftIndex t) ≃ OrdinaryFiniteGraftShape where
  toFun pair := pair.2.val
  invFun a := ⟨a.full, ⟨a, rfl⟩⟩
  left_inv := by rintro ⟨t, a, h⟩; subst t; rfl
  right_inv := fun _ => rfl

private def originalBlackShapesEquiv :
    (Σ p : OrdinaryRootTag, OrdinaryRootBlackSlot p.1 p.2 → Shape) ≃ OrdinaryFiniteGraftShape where
  toFun pair := ordinaryGraftOfBlackShapes pair.1.1 pair.1.2 pair.2
  invFun a := ⟨rootTag a, fun j => a.children j.val⟩
  left_inv := by
    rintro ⟨p, shapes⟩
    obtain ⟨s, red⟩ := p
    exact congrArg (Sigma.mk (⟨s, red⟩ : OrdinaryRootTag))
      (funext (ordinaryGraftOfBlackShapes_children s red shapes))
  right_inv := by
    intro a
    obtain ⟨s, red, children, redNil⟩ := a
    classical
    have hChildren : (ordinaryGraftOfBlackShapes s red
        (fun j => children j.val)).children = children := by
      funext j
      by_cases hj : red ≠ some j
      · exact ordinaryGraftOfBlackShapes_children s red _ ⟨j, hj⟩
      · change (if h : red ≠ some j then children j else BinaryTree.nil) = children j
        rw [dite_eq_right hj, redNil j (Classical.byContradiction hj)]
    let pack (x : {f : LeafNodeIndex s → Shape // ∀ j, red = some j → f j = .nil}) :
        OrdinaryFiniteGraftShape := ⟨s, red, x.val, x.property⟩
    let a := ordinaryGraftOfBlackShapes s red (fun j => children j.val)
    have h : (⟨a.children, a.redNil⟩ :
        {f : LeafNodeIndex s → Shape // ∀ j, red = some j → f j = .nil}) = ⟨children, redNil⟩ :=
      Subtype.ext hChildren
    exact congrArg pack h

attribute [local instance] ordinaryRootBlackSlotFintype

/-- The exact unconditioned branching component for one original root
patch. The black side trees retain their complete original angular law. -/
def ordinaryRootJointComponent (p : OrdinaryRootTag) : Measure OrdinaryRootForest :=
  ((patchWeight ⟨p.1, p.2.map Sum.inr⟩ • patchCellMeasure ⟨p.1, p.2.map Sum.inr⟩).prod
    (Measure.pi fun _ : OrdinaryRootBlackSlot p.1 p.2 => criticalTreeMeasure (Real.pi / 2))).map
    (Sigma.mk p)

private theorem ordinaryRootReadoutFibreMeasure_fromBlackShapes (p : OrdinaryRootTag)
    (shapes : OrdinaryRootBlackSlot p.1 p.2 → Shape) :
    let a := ordinaryGraftOfBlackShapes p.1 p.2 shapes
    ordinaryRootReadoutFibreMeasure a.full ⟨a, rfl⟩ =
      (ordinaryRootBlackShapeJoint p.1 p.2 shapes).map (Sigma.mk p) := by
  intro a
  let j : OrdinaryFiniteGraftIndex a.full := ⟨a, rfl⟩
  let read := Prod.map id (ordinaryGraftBlackForest a) ∘ splitOrdinaryFiniteGraft a.full j
  have hKids : Measurable (ordinaryGraftBlackForest a) := Measurable.of_eval fun k =>
    (WP.V5.BC.measurable_sigma_inclusion (a.children k.val)).comp (measurable_pi_apply k.val)
  have hRead : Measurable read :=
    (measurable_id.prodMap hKids).comp (splitOrdinaryFiniteGraft a.full j).measurable
  change ordinaryRootReadoutFibreMeasure a.full j = _
  unfold ordinaryRootBlackShapeJoint ordinaryRootReadoutFibreMeasure
  rw [Measure.map_map (WP.V5.BC.measurable_sigma_inclusion p) hRead]
  rfl

/-- The literal root and all original black children on the original
critical half-type probability have their exact branching distribution. -/
theorem ordinaryCriticalHalf_map_rootReadout :
    (criticalTreeMeasure (Real.pi / 2)).map ordinaryRootReadout =
      Measure.sum ordinaryRootJointComponent := by
  rw [ordinary_critical_half_eq_shape_sum,
    Measure.map_sum measurable_ordinaryRootReadout.aemeasurable]
  simp_rw [ordinaryHalfShapeComponent_map_ordinaryRootReadout]
  ext E hE
  simp_rw [Measure.sum_apply _ hE]
  have hT (p : OrdinaryRootTag) :
      ordinaryRootJointComponent p E =
        ∑' shapes : OrdinaryRootBlackSlot p.1 p.2 → Shape,
          (ordinaryRootBlackShapeJoint p.1 p.2 shapes).map (Sigma.mk p) E := by
    unfold ordinaryRootJointComponent
    rw [← ordinaryRootBranching_measure p.1 p.2,
      Measure.map_sum (WP.V5.BC.measurable_sigma_inclusion p).aemeasurable,
      Measure.sum_apply _ hE]
  simp_rw [hT]
  rw [← ENNReal.tsum_sigma, ← ENNReal.tsum_sigma]
  let e := allOriginalGrafts.trans originalBlackShapesEquiv.symm
  calc
    _ = ∑' f : Σ p : OrdinaryRootTag, OrdinaryRootBlackSlot p.1 p.2 → Shape,
        ordinaryRootReadoutFibreMeasure (e.symm f).1 (e.symm f).2 E :=
      (e.symm.tsum_eq (fun p => ordinaryRootReadoutFibreMeasure p.1 p.2 E)).symm
    _ = _ := by
      apply tsum_congr
      rintro ⟨p, a⟩
      change ordinaryRootReadoutFibreMeasure (ordinaryGraftOfBlackShapes p.1 p.2 a).full
        ⟨ordinaryGraftOfBlackShapes p.1 p.2 a, rfl⟩ E = _
      rw [ordinaryRootReadoutFibreMeasure_fromBlackShapes]

end WP.V5.Brownian.BC.OrdinaryOffspring
