import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftHalf

/-! The ordinary finite half-type tree splits at its original black frontier.
Its exact root patch and every finite branch give disjoint angular fibres
covering the original strict cells. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.OrdinaryOffspring
open VertexRoot hiding halfType
open Common ComponentPruning ComponentPatch ComponentCuts ComponentOriginal CyclicReroot
open FixedCutProduct TerminalPort CutRootComparison
open WP.V5.Brownian.BC.Geometry

structure OrdinaryFiniteGraftShape where
  skeleton : Shape
  red : Option (LeafNodeIndex skeleton)
  children : LeafNodeIndex skeleton → Shape
  redNil : ∀ i, red = some i → children i = .nil

def OrdinaryFiniteGraftShape.full (a : OrdinaryFiniteGraftShape) : Shape :=
  graftLeafShapes a.skeleton a.children

instance ordinaryFiniteGraftShape_countable : Countable OrdinaryFiniteGraftShape := by
  apply Function.Injective.countable (f := fun a : OrdinaryFiniteGraftShape =>
    (⟨a.skeleton,a.red,a.children⟩ :
      Σ s : Shape, Option (LeafNodeIndex s) × (LeafNodeIndex s → Shape)))
  rintro ⟨s,red,children,_⟩ ⟨s',red',children',_⟩ h
  have hs : s = s' := congrArg Sigma.fst h
  subst s'
  have hd : (red,children) = (red',children') := eq_of_heq (Sigma.mk.inj h).2
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hd
  rfl

abbrev OrdinaryFiniteGraftIndex (t : Shape) := {a : OrdinaryFiniteGraftShape // a.full = t}

def splitOrdinaryFiniteGraft (t : Shape) (a : OrdinaryFiniteGraftIndex t) :
    Coordinates t ≃ᵐ Coordinates a.val.skeleton × (∀ i, Coordinates (a.val.children i)) := by
  rcases a with ⟨a,h⟩
  subst t
  exact splitGraftedLeaves a.skeleton a.children

theorem splitOrdinaryFiniteGraft_apply (t : Shape) (a : OrdinaryFiniteGraftIndex t)
    (y : Coordinates t) : splitOrdinaryFiniteGraft t a y =
      splitGraftedLeaves a.val.skeleton a.val.children (cast (congrArg Coordinates a.property.symm) y) := by
  rcases a with ⟨a,rfl⟩
  rfl

def ordinaryFiniteGraftFibre (t : Shape) (a : OrdinaryFiniteGraftIndex t) : Set (Coordinates t) :=
  splitOrdinaryFiniteGraft t a ⁻¹' ordinaryBlackGraftDomain a.val.skeleton a.val.red a.val.children

theorem measurableSet_ordinaryFiniteGraftFibre (t : Shape) (a : OrdinaryFiniteGraftIndex t) :
    MeasurableSet (ordinaryFiniteGraftFibre t a) :=
  (measurableSet_ordinaryBlackGraftDomain _ _ _).preimage (splitOrdinaryFiniteGraft t a).measurable

theorem ordinaryFiniteGraftFibre_original_domain (t : Shape) (a : OrdinaryFiniteGraftIndex t)
    (y : Coordinates t) (hy : y ∈ ordinaryFiniteGraftFibre t a) :
    let x := splitOrdinaryFiniteGraft t a y
    WP.V5.BC.Admissible halfType.val t y ∧
    crop (decode t y) = fillPatchLeaves a.val.skeleton x.1 a.val.red
      (fun i => decode (a.val.children i) (x.2 i)) := by
  rcases a with ⟨a,rfl⟩
  intro x
  let s := a.skeleton
  let red := a.red
  let shape := a.children
  have hx : x ∈ ordinaryBlackGraftDomain s red shape := hy
  have hRoot : WP.V5.BC.Admissible halfType.val s x.1 := by
    apply (legacy_admissible _ _ _).mpr
    apply strictAdmissible_admissible
    have hIncoming : patchIncomingType (⟨s,red.map Sum.inr⟩ : PatchShape) = halfType.val := by
      have hnr : ¬ RootPortRed (⟨s,red.map Sum.inr⟩ : PatchShape) := by
        cases red <;> simp [RootPortRed]
      exact ite_eq_right hnr
    rw [← hIncoming]
    exact hx.1.1
  refine ⟨(admissible_splitGraftedLeaves _ _ _ y).mpr
    ⟨hRoot,fun i => (legacy_admissible _ _ _).mpr (strictAdmissible_admissible _ _ _ (hx.2.1 i))⟩,?_⟩
  have hCrop := crop_decode_grafted_black_cell s x.1 red shape x.2 a.redNil hx.1
    (fun i hi => ⟨allPositive_positiveHead _ (strict_decode_allPositive _ _ _ (hx.2.1 i)),hx.2.2 i hi⟩)
  change crop (decode (graftLeafShapes s shape) y) = _
  have hBack : (splitGraftedLeaves s shape).symm x = y := (splitGraftedLeaves s shape).symm_apply_apply _
  rwa [hBack] at hCrop

theorem actualOrdinaryFiniteGraftFibre_cover (t : Shape) (y : Coordinates t)
    (hy : StrictAdmissible halfType.val t y) :
    ∃ a : OrdinaryFiniteGraftIndex t, y ∈ ordinaryFiniteGraftFibre t a := by
  let c := crop (decode t y)
  let s := (skeletonCell c).1
  let x := (skeletonCell c).2
  let red := firstRed c
  let shape (j : LeafNodeIndex s) := (croppedLeafCell c j).1
  let children (j : LeafNodeIndex s) := (croppedLeafCell c j).2
  have hPos := strict_decode_allPositive t _ y hy
  have hPack : (⟨t,y⟩ : FiniteTree) =
      ⟨graftLeafShapes s shape,(splitGraftedLeaves s shape).symm (x,children)⟩ :=
    (pack_decode _ _).symm.trans (pack_actual_tree_eq_grafted_leaf_cells _ hPos)
  let hs := congrArg Sigma.fst hPack
  let a : OrdinaryFiniteGraftIndex t := ⟨⟨s,red,shape,croppedLeafCell_red_shape c⟩,hs.symm⟩
  refine ⟨a,?_⟩
  change splitOrdinaryFiniteGraft t a y ∈ ordinaryBlackGraftDomain s red shape
  rw [splitOrdinaryFiniteGraft_apply,cast_coordinates_eq_of_cell_eq hPack hs,
    (splitGraftedLeaves s shape).apply_symm_apply]
  change BlobPatchCell ⟨s,red.map Sum.inr⟩ x ∧
    (∀ j, StrictAdmissible (graftLeafIncoming halfType.val s x j) (shape j) (children j)) ∧
    (∀ j, red ≠ some j → incomingNonobtuse (decode (shape j) (children j)))
  have hPacked : StrictAdmissible halfType.val (packAngleTree (decode t y)).1
      (packAngleTree (decode t y)).2 :=
    (congrArg (fun p : FiniteTree => StrictAdmissible halfType.val p.1 p.2)
      (pack_decode t y)).mpr hy
  refine ⟨ordinaryHalfBlobPatchCell_crop _ hPacked,?_,?_⟩
  · have ht := (congrArg (fun p : FiniteTree => StrictAdmissible halfType.val p.1 p.2) hPack).mp hy
    have hSide := strictAdmissible_grafted_children halfType.val s shape _ ht
    rwa [(splitGraftedLeaves s shape).apply_symm_apply] at hSide
  · intro j _
    exact incomingNonobtuse_croppedLeafCell c (goodFrontier_crop _ hPos) j

theorem ordinaryFiniteGraftFibre_disjoint (t : Shape) :
    Pairwise (fun a b => Disjoint (ordinaryFiniteGraftFibre t a) (ordinaryFiniteGraftFibre t b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro y hyA hyB
  apply hab
  apply Subtype.ext
  rcases a with ⟨⟨s,red,children,hRed⟩,hT⟩
  rcases b with ⟨⟨s',red',children',hRed'⟩,hT'⟩
  let a : OrdinaryFiniteGraftIndex t := ⟨⟨s,red,children,hRed⟩,hT⟩
  let b : OrdinaryFiniteGraftIndex t := ⟨⟨s',red',children',hRed'⟩,hT'⟩
  let x := splitOrdinaryFiniteGraft t a y
  let x' := splitOrdinaryFiniteGraft t b y
  have hca := (ordinaryFiniteGraftFibre_original_domain t a y hyA).2
  have hcb := (ordinaryFiniteGraftFibre_original_domain t b y hyB).2
  change crop (decode t y) = fillPatchLeaves s x.1 red (fun j => decode (children j) (x.2 j)) at hca
  change crop (decode t y) = fillPatchLeaves s' x'.1 red' (fun j => decode (children' j) (x'.2 j)) at hcb
  have hc := congrArg cropData (hca.symm.trans hcb)
  rw [cropData_fillPatchLeaves,cropData_fillPatchLeaves] at hc
  have hs := congrArg Sigma.fst hc
  change s = s' at hs
  subst s'
  have hData : (x.1,red) = (x'.1,red') := eq_of_heq (Sigma.mk.inj hc).2
  have hRedEq : red = red' := congrArg Prod.snd hData
  subst red'
  have hChildren : children = children' := by
    funext j
    by_cases hj : red = some j
    · exact (hRed j hj).trans (hRed' j hj).symm
    · have hPayloadA := blackPayloadAt_fillPatchLeaves s x.1 red
        (fun i => decode (children i) (x.2 i)) j hj
      have hPayloadB := blackPayloadAt_fillPatchLeaves s x'.1 red
        (fun i => decode (children' i) (x'.2 i)) j hj
      rw [← hca] at hPayloadA
      rw [← hcb] at hPayloadB
      have hSame := Option.some.inj (hPayloadA.symm.trans hPayloadB)
      have hShape := congrArg (fun t => (packAngleTree t).1) hSame
      simpa only [pack_decode] using hShape
  subst children'
  rfl

theorem ordinaryFiniteGraftFibre_sum (t : Shape) :
    cellMeasure (Real.pi/2) t =
      Measure.sum (fun a : OrdinaryFiniteGraftIndex t =>
        (WP.V5.BC.angleVolume t).restrict (ordinaryFiniteGraftFibre t a)) := by
  let μ := WP.V5.BC.angleVolume t
  let S := {y : Coordinates t | WP.V5.BC.Admissible halfType.val t y}
  let T := ⋃ a, ordinaryFiniteGraftFibre t a
  have hCell : cellMeasure (Real.pi/2) t = μ.restrict S :=
    legacy_cellMeasure _ _ |>.symm
  have hSub : T ⊆ S := by
    intro y hy
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hy
    exact (ordinaryFiniteGraftFibre_original_domain t a y ha).1
  have hAE : ∀ᵐ y ∂μ.restrict S, y ∈ T := by
    rw [← hCell, Common.Followup.cellMeasure_eq_strict]
    rw [ae_restrict_iff' (CyclicReroot.measurableSet_strictAdmissible _ _)]
    exact Filter.Eventually.of_forall fun y hy =>
      Set.mem_iUnion.mpr (actualOrdinaryFiniteGraftFibre_cover t y hy)
  have hM : MeasurableSet S := WP.V5.BC.measurableSet_admissible _ _
  have hEq : S =ᵐ[μ] T := by
    filter_upwards [(ae_restrict_iff' hM).mp hAE] with y hy
    exact propext ⟨hy,fun h => hSub h⟩
  rw [hCell, Measure.restrict_congr_set hEq]
  exact Measure.restrict_iUnion (ordinaryFiniteGraftFibre_disjoint t)
    (measurableSet_ordinaryFiniteGraftFibre t)

theorem ordinaryFiniteGraftFibre_measure (t : Shape) (a : OrdinaryFiniteGraftIndex t) :
    WP.V5.BC.angleVolume t (ordinaryFiniteGraftFibre t a) =
      patchAngularVolume ⟨a.val.skeleton,a.val.red.map Sum.inr⟩ *
        ∏ i : LeafNodeIndex a.val.skeleton, cellMeasure (Real.pi/2) (a.val.children i) univ := by
  rcases a with ⟨a,rfl⟩
  let s := a.skeleton
  let red := a.red
  let shape := a.children
  let E := ordinaryBlackGraftDomain s red shape
  let e := splitGraftedLeaves s shape
  let P := (WP.V5.BC.angleVolume s).prod (Measure.pi fun j => WP.V5.BC.angleVolume (shape j))
  have hE := measurableSet_ordinaryBlackGraftDomain s red shape
  let halfSigmaFinite (i : LeafNodeIndex s) : SigmaFinite (cellMeasure (Real.pi/2) (shape i)) := by
    have he : cellMeasure (Real.pi/2) (shape i) = (WP.V5.BC.angleVolume (shape i)).restrict
        {x | StrictAdmissible (Real.pi/2) (shape i) x} :=
      Common.Followup.cellMeasure_eq_strict _ _
    rw [he]
    infer_instance
  change WP.V5.BC.angleVolume (graftLeafShapes s shape) (e ⁻¹' E) = _
  rw [← Measure.map_apply e.measurable hE, (measurePreserving_splitGraftedLeaves s shape).map_eq]
  change P E = _
  rw [← Measure.restrict_apply_univ, ordinaryBlackGraftDomain_eq_half_product s red shape a.redNil,
    show (univ : Set (Coordinates s × (∀ i, Coordinates (shape i)))) = univ ×ˢ univ from
      Set.univ_prod_univ.symm, Measure.prod_prod, Measure.pi_univ]
  rfl

end WP.V5.Brownian.BC.OrdinaryOffspring
