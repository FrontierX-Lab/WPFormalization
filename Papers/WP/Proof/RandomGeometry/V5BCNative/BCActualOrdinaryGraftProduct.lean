import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.UnmarkedRootGraftFibre
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftFiniteForest

/-! The unmarked ordinary root readout carries the actual root angular
chart and all complete black child trees with their product law. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

/-- The original constrained angle measure becomes the product chart
measure after the literal unmarked split. -/
theorem ordinaryFiniteGraftFibre_map_split (t : Shape) (a : OrdinaryFiniteGraftIndex t) :
    ((WP.V5.BC.angleVolume t).restrict (ordinaryFiniteGraftFibre t a)).map
      (splitOrdinaryFiniteGraft t a) =
    (patchCellMeasure ⟨a.val.skeleton, a.val.red.map Sum.inr⟩).prod
      (Measure.pi fun j => cellMeasure (Real.pi / 2) (a.val.children j)) := by
  rcases a with ⟨a, rfl⟩
  let s := a.skeleton
  let red := a.red
  let k := a.children
  let e := splitGraftedLeaves s k
  change ((WP.V5.BC.angleVolume (graftLeafShapes s k)).restrict
    (e ⁻¹' ordinaryBlackGraftDomain s red k)).map e = _
  rw [← Measure.restrict_map e.measurable (measurableSet_ordinaryBlackGraftDomain s red k),
    (measurePreserving_splitGraftedLeaves s k).map_eq]
  exact ordinaryBlackGraftDomain_eq_half_product s red k a.redNil

/-- The actual outgoing black slots of an unmarked ordinary root. -/
abbrev OrdinaryBlackChild (a : OrdinaryFiniteGraftShape) :=
  {i : LeafNodeIndex a.skeleton // a.red ≠ some i}

local instance ordinaryBlackChildFintype (a : OrdinaryFiniteGraftShape) :
    Fintype (OrdinaryBlackChild a) := Fintype.ofFinite _

/-- Read all complete black child trees from their own angle coordinates. -/
def ordinaryGraftBlackForest (a : OrdinaryFiniteGraftShape)
    (z : ∀ j, Coordinates (a.children j)) : OrdinaryBlackChild a → FiniteTree :=
  fun j => ⟨a.children j.val, z j.val⟩

private theorem halfAngleCellSigmaFinite (s : Shape) :
    SigmaFinite (cellMeasure (Real.pi / 2) s) := by
  rw [← legacy_cellMeasure]
  let : IsFiniteMeasure (WP.V5.BC.cellMeasure (Real.pi / 2) s) :=
    ⟨WP.V5.BC.cellMeasure_univ_lt_top (Real.pi / 2) s⟩
  infer_instance

private theorem measurable_ordinaryGraftBlackForest (a : OrdinaryFiniteGraftShape) :
    Measurable (ordinaryGraftBlackForest a) := by
  apply Measurable.of_eval
  intro j
  exact (WP.V5.BC.measurable_sigma_inclusion (a.children j.val)).comp (measurable_pi_apply j.val)

/-- Omitting the optional red slot loses no angular mass. Every other
coordinate packs into its actual complete black child tree. -/
theorem ordinaryGraftBlackForest_measure (a : OrdinaryFiniteGraftShape) :
    (Measure.pi (fun j => cellMeasure (Real.pi / 2) (a.children j))).map
      (ordinaryGraftBlackForest a) =
      Measure.pi (fun j : OrdinaryBlackChild a =>
        (cellMeasure (Real.pi / 2) (a.children j.val)).map (Sigma.mk (a.children j.val))) := by
  classical
  let P (j : LeafNodeIndex a.skeleton) := a.red ≠ some j
  let μ (j : LeafNodeIndex a.skeleton) := cellMeasure (Real.pi / 2) (a.children j)
  let (j : LeafNodeIndex a.skeleton) : SigmaFinite (μ j) := halfAngleCellSigmaFinite _
  let (j : {i // P i}) : SigmaFinite (μ j.val) := halfAngleCellSigmaFinite _
  let (j : {i // ¬ P i}) : SigmaFinite (μ j.val) := halfAngleCellSigmaFinite _
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun j => Coordinates (a.children j)) P
  have he := (measurePreserving_piEquivPiSubtypeProd μ P).map_eq
  have hOff : (Measure.pi fun j : {i // ¬ P i} => μ j.val) univ = 1 := by
    rw [Measure.pi_univ]
    apply Finset.prod_eq_one
    intro j _
    have hj : a.red = some j.val := Classical.byContradiction j.property
    change cellMeasure (Real.pi / 2) (a.children j.val) univ = 1
    rw [a.redNil j.val hj, halfNilAngleCell_univ]
  let pack (y : ∀ j : {i // P i}, Coordinates (a.children j.val)) (j : {i // P i}) :
      FiniteTree := ⟨a.children j.val, y j⟩
  have hPack : Measurable pack := Measurable.of_eval fun j =>
    (WP.V5.BC.measurable_sigma_inclusion (a.children j.val)).comp (measurable_pi_apply j)
  change (Measure.pi μ).map (pack ∘ Prod.fst ∘ e) = _
  rw [← Measure.map_map hPack (measurable_fst.comp e.measurable),
    ← Measure.map_map measurable_fst e.measurable, he, Measure.map_fst_prod, hOff, one_smul]
  let mapSigmaFinite (j : OrdinaryBlackChild a) :
      SigmaFinite ((μ j.val).map (Sigma.mk (a.children j.val))) :=
    (SourceConstruction.finiteTree_inclusion_embedding (a.children j.val)).sigmaFinite_map
  let packed (j : OrdinaryBlackChild a) (y : Coordinates (a.children j.val)) : FiniteTree :=
    ⟨a.children j.val, y⟩
  have hIndex : (ordinaryBlackChildFintype a : Fintype {i // P i}) = Subtype.fintype P :=
    Subsingleton.elim _ _
  rw [← hIndex]
  exact Measure.pi_map_pi (μ := fun j : OrdinaryBlackChild a => μ j.val) (f := packed) fun j =>
    (WP.V5.BC.measurable_sigma_inclusion (a.children j.val)).aemeasurable

/-- Fixed ordinary root, with the actual root angles and every original
black child as a complete tree. -/
theorem ordinaryFiniteGraftFibre_joint_blackForest (t : Shape) (a : OrdinaryFiniteGraftIndex t) :
    ((WP.V5.BC.angleVolume t).restrict (ordinaryFiniteGraftFibre t a)).map
      (Prod.map id (ordinaryGraftBlackForest a.val) ∘ splitOrdinaryFiniteGraft t a) =
    (patchCellMeasure ⟨a.val.skeleton, a.val.red.map Sum.inr⟩).prod
      (Measure.pi fun j : OrdinaryBlackChild a.val =>
        (cellMeasure (Real.pi / 2) (a.val.children j.val)).map
          (Sigma.mk (a.val.children j.val))) := by
  let rootSigmaFinite :
      SigmaFinite (patchCellMeasure ⟨a.val.skeleton, a.val.red.map Sum.inr⟩) := by
    unfold patchCellMeasure WP.V5.Brownian.BC.angleVolume
    infer_instance
  let sideSigmaFinite (j : LeafNodeIndex a.val.skeleton) :
      SigmaFinite (cellMeasure (Real.pi / 2) (a.val.children j)) := halfAngleCellSigmaFinite _
  have hForest := measurable_ordinaryGraftBlackForest a.val
  rw [← Measure.map_map (measurable_id.prodMap hForest) (splitOrdinaryFiniteGraft t a).measurable,
    ordinaryFiniteGraftFibre_map_split,
    ← Measure.map_prod_map _ _ measurable_id hForest,
    Measure.map_id, ordinaryGraftBlackForest_measure]

/-- The original normalized half-type component, with each actual root
chart reconstructed from its product patch and child measures. -/
theorem ordinaryHalfShapeComponent_graftProductSum (t : Shape) :
    ordinaryHalfShapeComponent t =
      Measure.sum (fun a : OrdinaryFiniteGraftIndex t => ordinaryHalfShapeCoefficient t •
        ((patchCellMeasure ⟨a.val.skeleton, a.val.red.map Sum.inr⟩).prod
          (Measure.pi fun i => cellMeasure (Real.pi / 2) (a.val.children i))).map
            (Sigma.mk t ∘ (splitOrdinaryFiniteGraft t a).symm)) := by
  have hM : Measurable (Sigma.mk t : Coordinates t → FiniteTree) :=
    WP.V5.BC.measurable_sigma_inclusion t
  ext E hE
  rw [ordinaryHalfShapeComponent, ordinaryFiniteGraftFibre_sum, Measure.smul_apply,
    smul_eq_mul, Measure.map_apply hM hE, Measure.sum_apply _ (hE.preimage hM),
    ← ENNReal.tsum_mul_left, Measure.sum_apply _ hE]
  apply tsum_congr
  intro a
  rw [← ordinaryFiniteGraftFibre_map_split t a, Measure.smul_apply, smul_eq_mul,
    Measure.map_map (hM.comp (splitOrdinaryFiniteGraft t a).symm.measurable)
      (splitOrdinaryFiniteGraft t a).measurable]
  have he : (Sigma.mk t ∘ (splitOrdinaryFiniteGraft t a).symm) ∘ splitOrdinaryFiniteGraft t a =
      Sigma.mk t := by
    funext x
    exact congrArg (Sigma.mk t) ((splitOrdinaryFiniteGraft t a).symm_apply_apply x)
  rw [he, Measure.map_apply hM hE]

/-- The original unconditioned ordinary tree law is the sum of the
products on its actual complete root and child charts. -/
theorem ordinaryCriticalHalf_graftProductSum :
    criticalTreeMeasure (Real.pi / 2) =
      Measure.sum (fun t : Shape =>
        Measure.sum (fun a : OrdinaryFiniteGraftIndex t => ordinaryHalfShapeCoefficient t •
          ((patchCellMeasure ⟨a.val.skeleton, a.val.red.map Sum.inr⟩).prod
            (Measure.pi fun i => cellMeasure (Real.pi / 2) (a.val.children i))).map
              (Sigma.mk t ∘ (splitOrdinaryFiniteGraft t a).symm))) := by
  rw [ordinary_critical_half_eq_shape_sum]
  exact congrArg Measure.sum (funext ordinaryHalfShapeComponent_graftProductSum)

end WP.V5.Brownian.BC.OrdinaryOffspring
