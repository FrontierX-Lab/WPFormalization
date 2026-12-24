import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftFiniteForest

/-! The same original marked black cut, with all complete finite sides
distributed as independent actual ordinary critical half-type trees. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot hiding halfType
open Common ComponentPruning FirstRecordExact FixedCutProduct RootCone SourceTail
open WP.V5.Brownian.BC.Geometry

local instance graftJointProbabilityOtherLeafFintype (s : Shape) (red : Option (LeafNodeIndex s))
    (mark : LeafNodeIndex s) : Fintype (GraftOtherBlackLeaf s red mark) := Fintype.ofFinite _

local instance graftJointProbabilityRootSideFintype (r : OrdinaryBlackGraftRoot) :
    Fintype r.SideLeaf := Fintype.ofFinite _

private theorem halfGraftFixedShapeMeasure_finite (s : Shape) :
    IsFiniteMeasure ((cellMeasure (Real.pi/2) s).map (Sigma.mk s)) := by
  constructor
  rw [Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) MeasurableSet.univ,Set.preimage_univ]
  rw [← legacy_cellMeasure (Real.pi/2) s]
  exact WP.V5.BC.cellMeasure_univ_lt_top _ _

private theorem ordinary_black_graft_joint_weighted_shape (a : OrdinaryBlackGraftShape) :
    let r := (ordinaryBlackGraftShape_sideEquiv a).1
    let p : PatchShape := ⟨a.skeleton,a.red.map Sum.inr⟩
    ((ENNReal.ofReal WP.V5.BC.criticalXi ^ (graftLeafPrefix a.skeleton a.children a.mark).sideLeaves) •
      ((patchCellMeasure p).prod (Measure.pi fun j => cellMeasure (Real.pi/2) (a.children j))).map
        (fun z => ordinaryBlackGraftReadout a.skeleton z.1 a.red a.mark a.markBlack
          (fun j => decode (a.children j) (z.2 j)))) =
      patchWeight p • ((patchCellMeasure p).prod (Measure.pi fun j : r.SideLeaf =>
        ordinaryHalfShapeComponent (a.children j.val))).map (ordinaryGraftRootSideReadout r) := by
  intro r p
  rw [original_black_graft_joint_forest_measure a]
  let I := GraftOtherBlackLeaf a.skeleton a.red a.mark
  let μ := patchCellMeasure p
  let child (j : I) := (cellMeasure (Real.pi/2) (a.children j.val)).map (Sigma.mk (a.children j.val))
  let coeff (j : I) := ordinaryHalfShapeCoefficient (a.children j.val)
  let ν := Measure.pi child
  let W := Measure.pi (fun j : I => ordinaryHalfShapeComponent (a.children j.val))
  let C := ∏ j : I, coeff j
  let w := ENNReal.ofReal WP.V5.BC.criticalXi ^ (graftLeafPrefix a.skeleton a.children a.mark).sideLeaves
  let F := ordinaryGraftRootSideReadout r
  change w • (μ.prod ν).map F = patchWeight p • (μ.prod W).map F
  let patchJointSigmaFinite : SigmaFinite μ := by
    change SigmaFinite ((WP.V5.BC.angleVolume a.skeleton).restrict {x | BlobPatchCell p x})
    infer_instance
  let originalJointChildFinite (j : I) : IsFiniteMeasure (child j) := halfGraftFixedShapeMeasure_finite _
  let weightedJointChildFinite (j : I) :
      IsFiniteMeasure (ordinaryHalfShapeComponent (a.children j.val)) := ordinaryHalfShapeComponent_finite _
  have hWeight : w = patchWeight p * C := by
    dsimp only [w,C,coeff,ordinaryHalfShapeCoefficient]
    rw [legacy_xi]
    exact ordinary_black_graft_leaf_weight a.skeleton a.red a.mark a.markBlack a.children a.redNil
  have hPi : W = C • ν := by
    apply Measure.pi_eq
    intro B hB
    rw [Measure.smul_apply,smul_eq_mul]
    change C * (Measure.pi child) (univ.pi B) = _
    rw [Measure.pi_pi]
    change (∏ j : I, coeff j) * (∏ j : I, child j (B j)) =
      ∏ j : I, (coeff j • child j) (B j)
    simp only [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  let scaledForestSigmaFinite : SigmaFinite (C • ν) :=
    (congrArg SigmaFinite hPi).mp (inferInstance : SigmaFinite W)
  have hProd : μ.prod (C • ν) = C • (μ.prod ν) := by
    apply Measure.prod_eq
    intro B D hB hD
    rw [Measure.smul_apply,smul_eq_mul,Measure.prod_prod,Measure.smul_apply,smul_eq_mul]
    ac_rfl
  rw [hWeight,← smul_smul,
    ← Measure.map_smul C (measurable_ordinaryGraftRootSideReadout r).aemeasurable,
    ← hProd,← hPi]

/-- Draw the exact marked angular root and at each other true black port
draw a whole original critical half-type finite tree independently. -/
def originalBlackKestenRootAndSides : Measure (BlackMutantRootSeed × (List Bool → Option AngleTree)) :=
  Measure.sum (fun r : OrdinaryBlackGraftRoot =>
    let p : PatchShape := ⟨r.skeleton,r.red.map Sum.inr⟩
    patchWeight p •
      ((patchCellMeasure p).prod (Measure.pi fun _ : r.SideLeaf => criticalTreeMeasure (Real.pi/2))).map
        (ordinaryGraftRootSideReadout r))

/-- Exact original joint marked-root and whole finite side offspring
probability on the actual first black cut. -/
theorem original_black_root_and_sides_eq_KestenRootAndSides :
    (cutRecordMeasure halfType).map (fun q => (blackMutantAtFirstCut q,blackSiblingAtFirstCut q)) =
      originalBlackKestenRootAndSides := by
  rw [original_black_root_and_sides_eq_global_graft_shapes]
  ext U hU
  simp only [originalBlackKestenRootAndSides,Measure.sum_apply _ hU]
  rw [← ordinaryBlackGraftShape_sideEquiv.symm.tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro r
  let p : PatchShape := ⟨r.skeleton,r.red.map Sum.inr⟩
  let F := ordinaryGraftRootSideReadout r
  let μ := patchCellMeasure p
  let χ (shapes : r.SideLeaf → Shape) : Measure (r.SideLeaf → FiniteTree) :=
    Measure.pi (fun i => ordinaryHalfShapeComponent (shapes i))
  let givenChildFinite (shapes : r.SideLeaf → Shape) (i : r.SideLeaf) :
      IsFiniteMeasure (ordinaryHalfShapeComponent (shapes i)) := ordinaryHalfShapeComponent_finite _
  let givenForestSigmaFinite (shapes : r.SideLeaf → Shape) : IsFiniteMeasure (χ shapes) := inferInstance
  have hCell (t : r.SideLeaf → Shape) :
      let a := ordinaryBlackGraftShape_sideEquiv.symm ⟨r,t⟩
      let p' : PatchShape := ⟨a.skeleton,a.red.map Sum.inr⟩
      ((ENNReal.ofReal WP.V5.BC.criticalXi ^ (graftLeafPrefix a.skeleton a.children a.mark).sideLeaves) •
        ((patchCellMeasure p').prod (Measure.pi fun j => cellMeasure (Real.pi/2) (a.children j))).map
          (fun z => ordinaryBlackGraftReadout a.skeleton z.1 a.red a.mark a.markBlack
            (fun j => decode (a.children j) (z.2 j)))) U =
        (patchWeight p • (μ.prod (χ t)).map F) U := by
    intro a p'
    rw [ordinary_black_graft_joint_weighted_shape a]
    have hShapes : (fun j : r.SideLeaf => a.children j.val) = t := by
      have he := ordinaryBlackGraftShape_sideEquiv.apply_symm_apply ⟨r,t⟩
      exact eq_of_heq (Sigma.mk.inj he).2
    change (patchWeight p • (μ.prod (χ (fun j => a.children j.val))).map F) U = _
    rw [hShapes]
  simp_rw [hCell]
  change _ = (patchWeight p •
    (μ.prod (Measure.pi (fun _ : r.SideLeaf => criticalTreeMeasure (Real.pi/2)))).map F) U
  rw [ordinary_critical_half_forest_eq_shape_sum, Measure.prod_sum_right μ χ,
    Measure.map_sum (measurable_ordinaryGraftRootSideReadout r).aemeasurable]
  simp only [Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ hU,← ENNReal.tsum_mul_left]
  rfl

/-- The native marked-root and full finite-side kernel has total mass one
on the exact original geometric law. -/
theorem originalBlackKestenRootAndSides_probability : IsProbabilityMeasure originalBlackKestenRootAndSides := by
  let S : SourceFamily := fun θ => Classical.choice (classical_spine_source_exists θ)
  let cutProbability : IsProbabilityMeasure (cutRecordMeasure halfType) :=
    cutRecordMeasure_probability S halfType (S halfType)
  have hF : Measurable (fun q => (blackMutantAtFirstCut q,blackSiblingAtFirstCut q)) :=
    measurable_blackMutantAtFirstCut.prodMk (Measurable.of_eval measurable_blackSiblingAtFirstCut)
  rw [← original_black_root_and_sides_eq_KestenRootAndSides]
  exact (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr cutProbability

/-- The exact original joint marked root and independent full finite
critical sides are independent of the full original continuing child. -/
theorem original_black_Kesten_first_step (S : SourceFamily) (T : ClassicalSpineSource halfType) :
    let F : CutRecord → BlackMutantRootSeed × (List Bool → Option AngleTree) :=
      fun q => (blackMutantAtFirstCut q,blackSiblingAtFirstCut q)
    (recordedCutLaw halfType T).map (Prod.map F id) =
      originalBlackKestenRootAndSides.prod (sourceTrajectoryLaw halfType (S halfType)) := by
  intro F
  simpa only [original_black_root_and_sides_eq_KestenRootAndSides] using
    black_first_cut_full_root_and_successor S T

end WP.V5.Brownian.BC.OrdinaryOffspring
