import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftShapeKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.FullSupport

/-! The actual finite side forest is read with every original shape and
angle. The fixed red and continuing slots have zero angular dimension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot hiding halfType
open Common ComponentPruning CodeCoordinates FirstRecordExact FixedCutProduct TerminalPort
open WP.V5.Brownian.BC.Geometry

local instance graftFiniteForestOtherBlackLeafFintype (s : Shape) (red : Option (LeafNodeIndex s))
    (mark : LeafNodeIndex s) : Fintype (GraftOtherBlackLeaf s red mark) := Fintype.ofFinite _

private theorem halfAngleCell_sigmaFinite (s : Shape) : SigmaFinite (cellMeasure (Real.pi/2) s) := by
  have he : cellMeasure (Real.pi/2) s = (WP.V5.BC.angleVolume s).restrict
      {z | StrictAdmissible (Real.pi/2) s z} :=
    Common.Followup.cellMeasure_eq_strict _ _
  rw [he]
  infer_instance

/-- The coordinate of every actual other black leaf is packed into its
complete original finite angle tree with the same shape. -/
def ordinaryGraftSideForest (a : OrdinaryBlackGraftShape)
    (z : ∀ j, Coordinates (a.children j)) :
    GraftOtherBlackLeaf a.skeleton a.red a.mark → FiniteTree :=
  fun j => ⟨a.children j.val,z j.val⟩

theorem measurable_ordinaryGraftSideForest (a : OrdinaryBlackGraftShape) :
    Measurable (ordinaryGraftSideForest a) := by
  apply Measurable.of_eval
  intro j
  exact (WP.V5.BC.measurable_sigma_inclusion (a.children j.val)).comp (measurable_pi_apply j.val)

private theorem original_graft_side_projection_volume (a : OrdinaryBlackGraftShape) :
    (Measure.pi (fun j => cellMeasure (Real.pi/2) (a.children j))).map
      (fun (z : ∀ i, Coordinates (a.children i))
        (j : GraftOtherBlackLeaf a.skeleton a.red a.mark) => z j.val) =
    Measure.pi (fun j : GraftOtherBlackLeaf a.skeleton a.red a.mark =>
      cellMeasure (Real.pi/2) (a.children j.val)) := by
  classical
  let P (j : LeafNodeIndex a.skeleton) := a.red ≠ some j ∧ j ≠ a.mark
  let aSigmaFinite (j : LeafNodeIndex a.skeleton) :
      SigmaFinite (cellMeasure (Real.pi/2) (a.children j)) := halfAngleCell_sigmaFinite _
  let projectedSigmaFinite (j : {i // P i}) :
      SigmaFinite (cellMeasure (Real.pi/2) (a.children j.val)) := halfAngleCell_sigmaFinite _
  let offSigmaFinite (j : {i // ¬ P i}) :
      SigmaFinite (cellMeasure (Real.pi/2) (a.children j.val)) := halfAngleCell_sigmaFinite _
  let μ := fun j : LeafNodeIndex a.skeleton => cellMeasure (Real.pi/2) (a.children j)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun j => Coordinates (a.children j)) P
  have hm := measurePreserving_piEquivPiSubtypeProd μ P
  have hOff : (Measure.pi fun j : {i // ¬ P i} => μ j.val) univ = 1 := by
    rw [Measure.pi_univ]
    apply Finset.prod_eq_one
    intro j _
    have hNil : a.children j.val = .nil := by
      by_cases hm : j.val = a.mark
      · rw [hm,a.markNil]
      · exact a.redNil j.val (Classical.byContradiction (fun hr => j.property ⟨hr,hm⟩))
    change cellMeasure (Real.pi/2) (a.children j.val) univ = 1
    rw [hNil,halfNilAngleCell_univ]
  change (Measure.pi μ).map (Prod.fst ∘ e) = (Measure.pi fun j : {i // P i} => μ j.val)
  have he : (Measure.pi μ).map e =
      (Measure.pi fun j : {i // P i} => μ j.val).prod (Measure.pi fun j : {i // ¬P i} => μ j.val) := by
    have hF : (graftFiniteForestOtherBlackLeafFintype a.skeleton a.red a.mark :
        Fintype {i // P i}) = Subtype.fintype P := Subsingleton.elim _ _
    rw [hF]
    exact hm.map_eq
  rw [← Measure.map_map measurable_fst e.measurable,he,Measure.map_fst_prod,hOff,one_smul]

/-- Pack each original finite black side shape with its exact complete
angles. The joint coordinate measure maps to the product of the native
fixed-shape finite-tree measures. -/
theorem ordinaryGraftSideForest_measure (a : OrdinaryBlackGraftShape) :
    (Measure.pi (fun j => cellMeasure (Real.pi/2) (a.children j))).map (ordinaryGraftSideForest a) =
      Measure.pi (fun j : GraftOtherBlackLeaf a.skeleton a.red a.mark =>
        (cellMeasure (Real.pi/2) (a.children j.val)).map (Sigma.mk (a.children j.val))) := by
  let I := GraftOtherBlackLeaf a.skeleton a.red a.mark
  let ν := Measure.pi fun j => cellMeasure (Real.pi/2) (a.children j)
  let select (z : ∀ j, Coordinates (a.children j)) (i : I) : Coordinates (a.children i.val) := z i.val
  let packed (y : ∀ i : I, Coordinates (a.children i.val)) (i : I) : FiniteTree := ⟨a.children i.val,y i⟩
  have hSelect : Measurable select := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hPack : Measurable packed := Measurable.of_eval fun i =>
    (WP.V5.BC.measurable_sigma_inclusion (a.children i.val)).comp (measurable_pi_apply i)
  let sourceSigmaFinite (i : I) : SigmaFinite (cellMeasure (Real.pi/2) (a.children i.val)) :=
    halfAngleCell_sigmaFinite _
  let packedSigmaFinite (i : I) :
      SigmaFinite ((cellMeasure (Real.pi/2) (a.children i.val)).map (Sigma.mk (a.children i.val))) :=
    (SourceConstruction.finiteTree_inclusion_embedding (a.children i.val)).sigmaFinite_map
  have hMap : ν.map select = Measure.pi (fun i : I => cellMeasure (Real.pi/2) (a.children i.val)) :=
    original_graft_side_projection_volume a
  change ν.map (packed ∘ select) = _
  rw [← Measure.map_map hPack hSelect,hMap]
  exact Measure.pi_map_pi fun i =>
    (WP.V5.BC.measurable_sigma_inclusion (a.children i.val)).aemeasurable

private def graftLiftSideTrees (r : OrdinaryBlackGraftRoot)
    (forest : r.SideLeaf → FiniteTree) (j : LeafNodeIndex r.skeleton) : AngleTree := by
  classical
  exact if h : r.red ≠ some j ∧ j ≠ r.mark then
    decode (forest ⟨j,h⟩).1 (forest ⟨j,h⟩).2 else .nil

/-- The original marked angular root together with its complete original
finite side trees, using their actual black leaf addresses. -/
def ordinaryGraftRootSideReadout (r : OrdinaryBlackGraftRoot)
    (z : Coordinates r.skeleton × (r.SideLeaf → FiniteTree)) :
    BlackMutantRootSeed × (List Bool → Option AngleTree) :=
  ordinaryBlackGraftReadout r.skeleton z.1 r.red r.mark r.markBlack (graftLiftSideTrees r z.2)

theorem measurable_ordinaryGraftRootSideReadout (r : OrdinaryBlackGraftRoot) :
    Measurable (ordinaryGraftRootSideReadout r) := by
  classical
  let A := Coordinates r.skeleton × (r.SideLeaf → FiniteTree)
  have hTree (j : LeafNodeIndex r.skeleton) :
      Measurable (fun z : A => graftLiftSideTrees r z.2 j) := by
    by_cases hj : r.red ≠ some j ∧ j ≠ r.mark
    · have h (z : A) : graftLiftSideTrees r z.2 j =
          decode (z.2 ⟨j,hj⟩).1 (z.2 ⟨j,hj⟩).2 := by
        unfold graftLiftSideTrees
        rw [dite_eq_left hj]
      simp_rw [h]
      exact measurable_decode.comp ((measurable_pi_apply (⟨j,hj⟩ : r.SideLeaf)).comp measurable_snd)
    · have h (z : A) : graftLiftSideTrees r z.2 j = .nil := by
        unfold graftLiftSideTrees
        rw [dite_eq_right hj]
      simp_rw [h]
      exact measurable_const
  let p : PatchShape := ⟨r.skeleton,r.red.map Sum.inr⟩
  have hRoot : Measurable (fun z : A =>
      (⟨p,z.1,blackPortAtLeaf r.skeleton r.red r.mark r.markBlack⟩ : BlackMutantRootSeed)) :=
    (WP.V5.BC.measurable_sigma_inclusion p).comp (measurable_fst.prodMk measurable_const)
  apply hRoot.prodMk
  apply Measurable.of_eval
  intro path
  by_cases hpath : path = nodeAddress r.skeleton (embedLeafNode r.skeleton r.mark)
  · change Measurable (fun z : A =>
      if path = nodeAddress r.skeleton (embedLeafNode r.skeleton r.mark) then none
      else blackPayloadAt (fillPatchLeaves r.skeleton z.1 r.red (graftLiftSideTrees r z.2)) path)
    simp only [hpath,ite_true]
    exact measurable_const
  · change Measurable (fun z : A =>
      if path = nodeAddress r.skeleton (embedLeafNode r.skeleton r.mark) then none
      else blackPayloadAt (fillPatchLeaves r.skeleton z.1 r.red (graftLiftSideTrees r z.2)) path)
    rw [show (fun z : A => if path = nodeAddress r.skeleton (embedLeafNode r.skeleton r.mark)
      then none else blackPayloadAt (fillPatchLeaves r.skeleton z.1 r.red (graftLiftSideTrees r z.2)) path) =
      (fun z : A => blackPayloadAt (fillPatchLeaves r.skeleton z.1 r.red (graftLiftSideTrees r z.2)) path) from
        funext fun z => ite_eq_right hpath]
    exact measurable_blackPayloadAt_fillPatchLeaves r.skeleton Prod.fst r.red
      (fun j z => graftLiftSideTrees r z.2 j) hTree path

private theorem decode_empty_shape (s : Shape) (h : s = .nil) (x : Coordinates s) :
    decode s x = .nil := by
  subst s
  rfl

/-- Packing the original full side trees preserves exactly the original
joint root and complete side address readout. -/
theorem ordinaryBlackGraftReadout_eq_rootSide (a : OrdinaryBlackGraftShape) :
    let r := (ordinaryBlackGraftShape_sideEquiv a).1
    (fun z : Coordinates a.skeleton × (∀ j, Coordinates (a.children j)) =>
      ordinaryBlackGraftReadout a.skeleton z.1 a.red a.mark a.markBlack
        (fun j => decode (a.children j) (z.2 j))) =
      ordinaryGraftRootSideReadout r ∘ Prod.map id (ordinaryGraftSideForest a) := by
  classical
  intro r
  funext z
  let root : OrdinaryBlackGraftRoot := ⟨a.skeleton,a.red,a.mark,a.markBlack,a.nontrivial⟩
  have hKids : (fun j => decode (a.children j) (z.2 j)) =
      graftLiftSideTrees root (ordinaryGraftSideForest a z.2) := by
    funext j
    by_cases hj : a.red ≠ some j ∧ j ≠ a.mark
    · symm
      unfold graftLiftSideTrees
      dsimp only [root]
      rw [dite_eq_left hj]
      rfl
    · have hNil : a.children j = .nil := by
        by_cases hm : j = a.mark
        · rw [hm,a.markNil]
        · exact a.redNil j (Classical.byContradiction (fun hr => hj ⟨hr,hm⟩))
      unfold graftLiftSideTrees
      dsimp only [root]
      rw [dite_eq_right hj,decode_empty_shape _ hNil]
  exact congrArg (ordinaryBlackGraftReadout a.skeleton z.1 a.red a.mark a.markBlack) hKids

/-- On each fixed actual retained and side shape, the original joint
output is obtained by taking the product patch volume and the original
complete fixed-shape side-tree measures. -/
theorem original_black_graft_joint_forest_measure (a : OrdinaryBlackGraftShape) :
    let r := (ordinaryBlackGraftShape_sideEquiv a).1
    let μ := patchCellMeasure ⟨a.skeleton,a.red.map Sum.inr⟩
    let ν := Measure.pi fun j => cellMeasure (Real.pi/2) (a.children j)
    let ρ := Measure.pi fun j : GraftOtherBlackLeaf a.skeleton a.red a.mark =>
      (cellMeasure (Real.pi/2) (a.children j.val)).map (Sigma.mk (a.children j.val))
    (μ.prod ν).map (fun z => ordinaryBlackGraftReadout a.skeleton z.1 a.red a.mark a.markBlack
        (fun j => decode (a.children j) (z.2 j))) =
      (μ.prod ρ).map (ordinaryGraftRootSideReadout r) := by
  intro r μ ν ρ
  let rootPatchSigmaFinite : SigmaFinite μ := by
    change SigmaFinite ((WP.V5.BC.angleVolume a.skeleton).restrict {x |
      BlobPatchCell ⟨a.skeleton,a.red.map Sum.inr⟩ x})
    infer_instance
  let rootSideSigmaFinite (j : LeafNodeIndex a.skeleton) :
      SigmaFinite (cellMeasure (Real.pi/2) (a.children j)) := halfAngleCell_sigmaFinite _
  have hPack := measurable_ordinaryGraftSideForest a
  have hPair : Measurable (Prod.map (id : Coordinates a.skeleton → Coordinates a.skeleton)
      (ordinaryGraftSideForest a)) := measurable_id.prodMap hPack
  rw [ordinaryBlackGraftReadout_eq_rootSide a,
    ← Measure.map_map (measurable_ordinaryGraftRootSideReadout r) hPair,
    ← Measure.map_prod_map μ ν measurable_id hPack]
  have hPackMap : ν.map (ordinaryGraftSideForest a) = ρ := ordinaryGraftSideForest_measure a
  rw [Measure.map_id,hPackMap]

end WP.V5.Brownian.BC.OrdinaryOffspring
