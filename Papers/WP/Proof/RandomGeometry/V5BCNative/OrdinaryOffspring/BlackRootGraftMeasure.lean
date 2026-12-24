import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftPartition

/-! The native first-cut law summed over the actual fixed-shape product
angle cells, including the entire original finite side forest. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common ComponentPruning
open FixedCutProduct FirstRecordExact
open WP.V5.Brownian.BC.Geometry

/-- Any Borel readout of the literal native first cut has the exact
countable product-coordinate expansion. The actual stopped source and
all finite side-branch shapes are kept throughout the change of variables. -/
theorem map_original_cutRecord_halfType_eq_blackGraft_cells {A : Type*} [MeasurableSpace A]
    (F : CutRecord → A) (hF : Measurable F) :
    (cutRecordMeasure halfType).map F =
      Measure.sum (fun h =>
        Measure.sum (fun c : WP.V5.BC.PrefixIndex (h+1) =>
          (ENNReal.ofReal WP.V5.BC.criticalXi ^ c.val.sideLeaves) •
            Measure.sum (fun a : OriginalStoppedBlackGraftIndex c.val =>
              (((WP.V5.BC.angleVolume a.skeleton).prod
                (Measure.pi fun j => WP.V5.BC.angleVolume (a.children j))).restrict
                  (ordinaryBlackGraftDomain a.skeleton a.red a.children)).map
                (F ∘ recordMk h ∘ prefixCellReadout h c ∘
                  (splitStoppedBlackGraft h c a.skeleton a.children a.shape_eq).symm)))) := by
  rw [map_cutRecordMeasure_halfType_eq_stopped_cells F hF]
  apply congrArg Measure.sum
  funext h
  apply congrArg Measure.sum
  funext c
  let f := F ∘ recordMk h ∘ prefixCellReadout h c
  have hf : Measurable f := hF.comp ((measurable_recordMk h).comp (measurable_prefixCellReadout h c))
  rw [originalStoppedBlackGraftFibre_sum h c,Measure.map_sum hf.aemeasurable]
  congr 1
  apply congrArg Measure.sum
  funext a
  let e := splitStoppedBlackGraft h c a.skeleton a.children a.shape_eq
  have hSub : originalStoppedBlackGraftFibre h c a ⊆ halfStoppedPrefixCell h c := by
    intro y hy
    exact (original_stopped_blackGraft_domain h c a.skeleton a.red a.children a.mark
      a.markBlack a.markNil a.redNil a.context a.shape_eq y hy).1
  have he := original_stopped_blackGraft_volume h c a.skeleton a.red a.children a.mark
    a.markBlack a.markNil a.redNil a.context a.shape_eq
  dsimp only at he
  have hset : halfStoppedPrefixCell h c ∩ e ⁻¹' ordinaryBlackGraftDomain a.skeleton a.red a.children =
      originalStoppedBlackGraftFibre h c a := inter_eq_right.mpr hSub
  rw [hset] at he
  let m := (WP.V5.BC.angleVolume (c.val.plug .nil)).restrict (originalStoppedBlackGraftFibre h c a)
  let n := ((WP.V5.BC.angleVolume a.skeleton).prod
      (Measure.pi fun j => WP.V5.BC.angleVolume (a.children j))).restrict
        (ordinaryBlackGraftDomain a.skeleton a.red a.children)
  have hMap : m.map e = n := he
  change m.map f = n.map (f ∘ e.symm)
  rw [← hMap, Measure.map_map (hf.comp e.symm.measurable) e.measurable]
  congr 1
  funext y
  exact congrArg f (e.symm_apply_apply y).symm

/-- The actual marked angular root and every complete original side branch
have the native product-angle expansion on the same finite shape fibres. -/
theorem original_black_root_and_sides_eq_blackGraft_cells :
    let F : CutRecord → BlackMutantRootSeed × (List Bool → Option AngleTree) :=
      fun q => (blackMutantAtFirstCut q, blackSiblingAtFirstCut q)
    (cutRecordMeasure halfType).map F =
      Measure.sum (fun h =>
        Measure.sum (fun c : WP.V5.BC.PrefixIndex (h+1) =>
          (ENNReal.ofReal WP.V5.BC.criticalXi ^ c.val.sideLeaves) •
            Measure.sum (fun a : OriginalStoppedBlackGraftIndex c.val =>
              (((WP.V5.BC.angleVolume a.skeleton).prod
                (Measure.pi fun j => WP.V5.BC.angleVolume (a.children j))).restrict
                  (ordinaryBlackGraftDomain a.skeleton a.red a.children)).map
                (F ∘ recordMk h ∘ prefixCellReadout h c ∘
                  (splitStoppedBlackGraft h c a.skeleton a.children a.shape_eq).symm)))) := by
  intro F
  exact map_original_cutRecord_halfType_eq_blackGraft_cells F
    (measurable_blackMutantAtFirstCut.prodMk (Measurable.of_eval measurable_blackSiblingAtFirstCut))

end WP.V5.Brownian.BC.OrdinaryOffspring
