import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryGraftProduct
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.UnmarkedCutRootNormalization

/-! On each actual finite split chart the original root and complete black
children carry exactly the correctly normalized product, including the
forced red-leaf coefficient. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

attribute [local instance] ordinaryBlackChildFintype

local instance redChildComplementFintype (a : OrdinaryFiniteGraftShape) :
    Fintype {j : LeafNodeIndex a.skeleton // ¬ a.red ≠ some j} := Fintype.ofFinite _

private theorem ordinaryGraft_red_coefficient (a : OrdinaryFiniteGraftShape) :
    (∏ j : {i : LeafNodeIndex a.skeleton // ¬ a.red ≠ some i},
        ordinaryHalfShapeCoefficient (a.children j.val)) =
      if a.red.isSome then ordinaryHalfShapeMass .nil else 1 := by
  classical
  by_cases h : a.red = none
  · have : IsEmpty {i : LeafNodeIndex a.skeleton // ¬ a.red ≠ some i} :=
      ⟨fun j => j.property (by simp [h])⟩
    rw [Fintype.prod_empty]
    simp [h]
  · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp h
    let j : {k : LeafNodeIndex a.skeleton // ¬ a.red ≠ some k} := ⟨i, by simp [hi]⟩
    let : Unique {j : LeafNodeIndex a.skeleton // ¬ a.red ≠ some j} :=
      ⟨⟨j⟩, fun k => Subtype.ext (by
        have hk := Classical.byContradiction k.property
        exact (Option.some.inj (hi.symm.trans hk)).symm)⟩
    rw [Fintype.prod_subsingleton _ j]
    change ordinaryHalfShapeCoefficient (a.children j.val) = _
    rw [a.redNil _ (by simpa only [j] using hi), hi]
    simp [ordinaryHalfShapeCoefficient, ordinaryHalfShapeMass, halfNilAngleCell_univ]

/-- The scalar on an actual ordinary root chart is the angular root weight
multiplied by the original normalized shape weights of all black children. -/
theorem ordinaryGraft_shape_coefficient_product (a : OrdinaryFiniteGraftShape) :
    ordinaryHalfShapeCoefficient a.full =
      patchWeight ⟨a.skeleton, a.red.map Sum.inr⟩ *
        ∏ j : OrdinaryBlackChild a, ordinaryHalfShapeCoefficient (a.children j.val) := by
  classical
  let P (j : LeafNodeIndex a.skeleton) := a.red ≠ some j
  let C (j : LeafNodeIndex a.skeleton) := ordinaryHalfShapeCoefficient (a.children j)
  have hF : (ordinaryBlackChildFintype a : Fintype {i // P i}) = Subtype.fintype P :=
    Subsingleton.elim _ _
  unfold ordinaryHalfShapeCoefficient OrdinaryFiniteGraftShape.full
  rw [ordinaryWholeGraft_leaf_weight, ordinaryPatchWeight_unmarked]
  change ENNReal.ofReal ordinaryQ ^ (a.skeleton.numLeaves - 1) * ∏ j, C j =
    ENNReal.ofReal ordinaryQ ^ (a.skeleton.numLeaves - 1) *
      (if a.red.isSome then ordinaryHalfShapeMass .nil else 1) * ∏ j : OrdinaryBlackChild a, C j.val
  have hR : (redChildComplementFintype a : Fintype {i // ¬ P i}) =
      Subtype.fintype (fun i => ¬ P i) := Subsingleton.elim _ _
  have hPartition : (∏ j : OrdinaryBlackChild a, C j.val) *
      (∏ j : {i : LeafNodeIndex a.skeleton // ¬ a.red ≠ some i}, C j.val) =
        ∏ j, C j := by
    rw [hF, hR]
    exact Fintype.prod_subtype_mul_prod_subtype P C
  have hRed : (∏ j : {i : LeafNodeIndex a.skeleton // ¬ a.red ≠ some i}, C j.val) =
      if a.red.isSome then ordinaryHalfShapeMass .nil else 1 :=
    ordinaryGraft_red_coefficient a
  rw [← hPartition, hRed]
  ac_rfl

private theorem ordinaryShapeComponent_pi (a : OrdinaryFiniteGraftShape) :
    (Measure.pi fun j : OrdinaryBlackChild a => ordinaryHalfShapeComponent (a.children j.val)) =
      (∏ j : OrdinaryBlackChild a, ordinaryHalfShapeCoefficient (a.children j.val)) •
        Measure.pi (fun j : OrdinaryBlackChild a =>
          (cellMeasure (Real.pi / 2) (a.children j.val)).map
            (Sigma.mk (a.children j.val))) := by
  let (j : OrdinaryBlackChild a) :
      IsFiniteMeasure (ordinaryHalfShapeComponent (a.children j.val)) :=
    ordinaryHalfShapeComponent_finite _
  let unweighted (j : OrdinaryBlackChild a) :=
    (cellMeasure (Real.pi / 2) (a.children j.val)).map (Sigma.mk (a.children j.val))
  let (j : OrdinaryBlackChild a) : IsFiniteMeasure (unweighted j) := by
    have : IsFiniteMeasure (cellMeasure (Real.pi / 2) (a.children j.val)) := by
      rw [← legacy_cellMeasure]
      exact ⟨WP.V5.BC.cellMeasure_univ_lt_top _ _⟩
    infer_instance
  change _ = _ • Measure.pi unweighted
  apply Measure.pi_eq
  intro E hE
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  rw [← Finset.prod_mul_distrib]
  rfl

/-- The exact original ordinary probability on a fixed graft chart gives
its native angular root measure and the independent original black children
on their true normalized shape components. -/
theorem ordinaryWeightedGraftFibre_joint_blackForest (t : Shape) (a : OrdinaryFiniteGraftIndex t) :
    (ordinaryHalfShapeCoefficient t •
      (WP.V5.BC.angleVolume t).restrict (ordinaryFiniteGraftFibre t a)).map
      (Prod.map id (ordinaryGraftBlackForest a.val) ∘ splitOrdinaryFiniteGraft t a) =
    (patchWeight ⟨a.val.skeleton, a.val.red.map Sum.inr⟩ •
      patchCellMeasure ⟨a.val.skeleton, a.val.red.map Sum.inr⟩).prod
      (Measure.pi fun j : OrdinaryBlackChild a.val =>
        ordinaryHalfShapeComponent (a.val.children j.val)) := by
  have hForest : Measurable (ordinaryGraftBlackForest a.val) := Measurable.of_eval fun j =>
    (WP.V5.BC.measurable_sigma_inclusion (a.val.children j.val)).comp (measurable_pi_apply j.val)
  have hSplit := (measurable_id.prodMap hForest).comp (splitOrdinaryFiniteGraft t a).measurable
  rw [Measure.map_smul _ hSplit.aemeasurable, ordinaryFiniteGraftFibre_joint_blackForest,
    congrArg ordinaryHalfShapeCoefficient a.property.symm,
    ordinaryGraft_shape_coefficient_product, ordinaryShapeComponent_pi]
  let unweighted (j : OrdinaryBlackChild a.val) :=
    (cellMeasure (Real.pi / 2) (a.val.children j.val)).map (Sigma.mk (a.val.children j.val))
  let (j : OrdinaryBlackChild a.val) : IsFiniteMeasure (unweighted j) := by
    have : IsFiniteMeasure (cellMeasure (Real.pi / 2) (a.val.children j.val)) := by
      rw [← legacy_cellMeasure]
      exact ⟨WP.V5.BC.cellMeasure_univ_lt_top _ _⟩
    infer_instance
  simp only [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  congr 1
  exact mul_comm _ _

end WP.V5.Brownian.BC.OrdinaryOffspring
