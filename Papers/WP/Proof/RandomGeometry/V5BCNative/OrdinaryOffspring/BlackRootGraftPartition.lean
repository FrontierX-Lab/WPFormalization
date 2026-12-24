import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftFibre
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftInverse

/-! Each original stopped angular cell is partitioned by the actual retained
shape, its genuine red and marked leaf data, and all complete branch shapes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot hiding halfType
open Common ComponentPruning ComponentPatch ComponentCuts ComponentOriginal
open FixedCutProduct TerminalPort
open WP.V5.Brownian.BC.Geometry

theorem incomingNonobtuse_croppedLeafCell (c : CroppedTree) (hc : GoodFrontier c)
    (j : LeafNodeIndex (skeletonCell c).1) :
    incomingNonobtuse (decode (croppedLeafCell c j).1 (croppedLeafCell c j).2) := by
  unfold croppedLeafCell
  rw [decode_pack]
  induction c with
  | redLeaf => trivial
  | blackLeaf t => cases j; exact hc.2
  | cubic ab l r hl hr =>
    cases j with
    | inl j => exact hl hc.1 j
    | inr j => exact hr hc.2 j

theorem cast_coordinates_eq_of_cell_eq {s t : Shape} {x : Coordinates s} {z : Coordinates t}
    (h : (⟨s,x⟩ : FiniteTree) = ⟨t,z⟩) (hs : s = t) :
    cast (congrArg Coordinates hs) x = z := by
  subst t
  exact eq_of_heq (Sigma.mk.inj h).2

/-- The original stopped prefix measure lies a.e. in an actual fixed
graft-shape fibre, with its full original root and branch angle domains. -/
theorem ae_original_stopped_blackGraft_domain_cover (h : ℕ)
    (ctx : WP.V5.BC.PrefixIndex (h+1)) :
    ∀ᵐ y ∂(WP.V5.BC.angleVolume (ctx.val.plug .nil)).restrict (halfStoppedPrefixCell h ctx),
      ∃ (s : Shape) (red : Option (LeafNodeIndex s)) (shape : LeafNodeIndex s → Shape)
        (i : LeafNodeIndex s),
        red ≠ some i ∧ shape i = .nil ∧ (∀ j, red = some j → shape j = .nil) ∧
        ctx.val = graftLeafPrefix s shape i ∧
        ∃ hs : ctx.val.plug .nil = graftLeafShapes s shape,
          splitStoppedBlackGraft h ctx s shape hs y ∈ ordinaryBlackGraftDomain s red shape := by
  filter_upwards [ae_halfStoppedPrefixCell_strict h ctx,
    ae_original_stopped_context_eq_recovered_graft h ctx] with y hy hMark
  let t := decode (ctx.val.plug .nil) y
  let c := crop t
  let s := (skeletonCell c).1
  let x := (skeletonCell c).2
  let red := firstRed c
  let shape (j : LeafNodeIndex s) := (croppedLeafCell c j).1
  let children (j : LeafNodeIndex s) := (croppedLeafCell c j).2
  obtain ⟨i,hi,_,hNil,hCtx⟩ := hMark
  have hPos : allPositive t := strict_decode_allPositive _ _ _ hy
  have hPack : (⟨ctx.val.plug .nil,y⟩ : FiniteTree) =
      ⟨graftLeafShapes s shape,(splitGraftedLeaves s shape).symm (x,children)⟩ :=
    (pack_decode _ _).symm.trans (pack_actual_tree_eq_grafted_leaf_cells t hPos)
  let hs := congrArg Sigma.fst hPack
  refine ⟨s,red,shape,i,hi,hNil,croppedLeafCell_red_shape c,hCtx.symm,hs,?_⟩
  rw [splitStoppedBlackGraft_apply,cast_coordinates_eq_of_cell_eq hPack hs,
    (splitGraftedLeaves s shape).apply_symm_apply]
  change BlobPatchCell ⟨s,red.map Sum.inr⟩ x ∧
    (∀ j, StrictAdmissible (graftLeafIncoming halfType.val s x j) (shape j) (children j)) ∧
    (∀ j, red ≠ some j → incomingNonobtuse (decode (shape j) (children j)))
  have hyPacked : StrictAdmissible halfType.val (packAngleTree t).1 (packAngleTree t).2 :=
    (congrArg (fun p : FiniteTree => StrictAdmissible halfType.val p.1 p.2)
      (pack_decode (ctx.val.plug .nil) y)).mpr hy
  refine ⟨ordinaryHalfBlobPatchCell_crop t hyPacked,?_,?_⟩
  · have ht := (congrArg (fun p : FiniteTree => StrictAdmissible halfType.val p.1 p.2) hPack).mp hy
    have hSide := strictAdmissible_grafted_children halfType.val s shape _ ht
    rwa [(splitGraftedLeaves s shape).apply_symm_apply] at hSide
  · intro j _
    exact incomingNonobtuse_croppedLeafCell c (goodFrontier_crop t hPos) j

/-- Shape indices of each actual graft fibre of the original stopped context.
The marked and retained red leaf shapes are the original empty slots. -/
structure OriginalStoppedBlackGraftIndex (ctx : WP.V5.BC.PrefixContext Unit) where
  skeleton : Shape
  red : Option (LeafNodeIndex skeleton)
  children : LeafNodeIndex skeleton → Shape
  mark : LeafNodeIndex skeleton
  markBlack : red ≠ some mark
  markNil : children mark = .nil
  redNil : ∀ i, red = some i → children i = .nil
  context : ctx = graftLeafPrefix skeleton children mark

instance originalStoppedBlackGraftIndex_countable (ctx : WP.V5.BC.PrefixContext Unit) :
    Countable (OriginalStoppedBlackGraftIndex ctx) := by
  apply Function.Injective.countable (f := fun a : OriginalStoppedBlackGraftIndex ctx =>
    (⟨a.skeleton,a.red,a.mark,a.children⟩ :
      Σ s : Shape, Option (LeafNodeIndex s) × LeafNodeIndex s × (LeafNodeIndex s → Shape)))
  rintro ⟨s,red,children,mark,_,_,_,_⟩ ⟨s',red',children',mark',_,_,_,_⟩ h
  have hs : s = s' := congrArg Sigma.fst h
  subst s'
  have hd : (red,mark,children) = (red',mark',children') := eq_of_heq (Sigma.mk.inj h).2
  have hr : red = red' := congrArg Prod.fst hd
  have hm : mark = mark' := congrArg (fun d => d.2.1) hd
  have ht : children = children' := congrArg (fun d => d.2.2) hd
  subst red'
  subst mark'
  subst children'
  rfl

theorem OriginalStoppedBlackGraftIndex.shape_eq {ctx : WP.V5.BC.PrefixContext Unit}
    (a : OriginalStoppedBlackGraftIndex ctx) : ctx.plug .nil = graftLeafShapes a.skeleton a.children := by
  calc
    ctx.plug .nil = (graftLeafPrefix a.skeleton a.children a.mark).plug .nil :=
      congrArg (fun c : WP.V5.BC.PrefixContext Unit => c.plug .nil) a.context
    _ = (graftLeafPrefix a.skeleton a.children a.mark).plug (a.children a.mark) :=
      congrArg (graftLeafPrefix a.skeleton a.children a.mark).plug a.markNil.symm
    _ = _ := graftLeafPrefix_plug _ _ _

/-- The actual fibre of the original native stopped coordinates, specified
by exactly the shape and complete original child shapes. -/
def originalStoppedBlackGraftFibre (h : ℕ) (ctx : WP.V5.BC.PrefixIndex (h+1))
    (a : OriginalStoppedBlackGraftIndex ctx.val) : Set (Coordinates (ctx.val.plug .nil)) :=
  splitStoppedBlackGraft h ctx a.skeleton a.children a.shape_eq ⁻¹'
    ordinaryBlackGraftDomain a.skeleton a.red a.children

theorem measurableSet_originalStoppedBlackGraftFibre (h : ℕ) (ctx : WP.V5.BC.PrefixIndex (h+1))
    (a : OriginalStoppedBlackGraftIndex ctx.val) :
    MeasurableSet (originalStoppedBlackGraftFibre h ctx a) :=
  (measurableSet_ordinaryBlackGraftDomain a.skeleton a.red a.children).preimage
    (splitStoppedBlackGraft h ctx a.skeleton a.children a.shape_eq).measurable

private theorem originalStoppedBlackGraftFibre_domain (h : ℕ) (ctx : WP.V5.BC.PrefixIndex (h+1))
    (a : OriginalStoppedBlackGraftIndex ctx.val)
    (y : Coordinates (ctx.val.plug .nil)) (hy : y ∈ originalStoppedBlackGraftFibre h ctx a) :
    let e := splitStoppedBlackGraft h ctx a.skeleton a.children a.shape_eq
    y ∈ halfStoppedPrefixCell h ctx ∧
    prefixContextAddress ctx.val = nodeAddress a.skeleton (embedLeafNode a.skeleton a.mark) ∧
    crop (decode (ctx.val.plug .nil) y) =
      fillPatchLeaves a.skeleton (e y).1 a.red (fun j => decode (a.children j) ((e y).2 j)) :=
  original_stopped_blackGraft_domain h ctx _ _ _ _ a.markBlack a.markNil a.redNil a.context a.shape_eq y hy

/-- Distinct complete native shape fibres cannot contain the same genuine
stopped root with its exact retained tree and mark. -/
theorem originalStoppedBlackGraftFibre_disjoint (h : ℕ) (ctx : WP.V5.BC.PrefixIndex (h+1)) :
    Pairwise (fun a b => Disjoint (originalStoppedBlackGraftFibre h ctx a)
      (originalStoppedBlackGraftFibre h ctx b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro y hyA hyB
  apply hab
  rcases a with ⟨s,red,children,mark,hBlack,hNil,hRed,hCtx⟩
  rcases b with ⟨s',red',children',mark',hBlack',hNil',hRed',hCtx'⟩
  let a : OriginalStoppedBlackGraftIndex ctx.val := ⟨s,red,children,mark,hBlack,hNil,hRed,hCtx⟩
  let b : OriginalStoppedBlackGraftIndex ctx.val := ⟨s',red',children',mark',hBlack',hNil',hRed',hCtx'⟩
  let x := splitStoppedBlackGraft h ctx s children a.shape_eq y
  let x' := splitStoppedBlackGraft h ctx s' children' b.shape_eq y
  obtain ⟨_,ha,hca⟩ := originalStoppedBlackGraftFibre_domain h ctx a y hyA
  obtain ⟨_,hb,hcb⟩ := originalStoppedBlackGraftFibre_domain h ctx b y hyB
  change crop (decode (ctx.val.plug .nil) y) =
    fillPatchLeaves s x.1 red (fun j => decode (children j) (x.2 j)) at hca
  change crop (decode (ctx.val.plug .nil) y) =
    fillPatchLeaves s' x'.1 red' (fun j => decode (children' j) (x'.2 j)) at hcb
  have hc := congrArg cropData (hca.symm.trans hcb)
  rw [cropData_fillPatchLeaves,cropData_fillPatchLeaves] at hc
  have hs : s = s' := congrArg Sigma.fst hc
  subst s'
  have hData : (x.1,red) = (x'.1,red') := eq_of_heq (Sigma.mk.inj hc).2
  have hRedEq : red = red' := congrArg Prod.snd hData
  subst red'
  have hMarked : mark = mark' :=
    blackPatch_embedLeafNode_injective s (nodeAddress_injective s (ha.symm.trans hb))
  subst mark'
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

/-- The countable genuine graft fibres partition the entire original
stopped angle measure. The only discarded boundaries are the earlier
zero-coordinate hyperplanes already shown to have measure zero. -/
theorem originalStoppedBlackGraftFibre_sum (h : ℕ) (ctx : WP.V5.BC.PrefixIndex (h+1)) :
    (WP.V5.BC.angleVolume (ctx.val.plug .nil)).restrict (halfStoppedPrefixCell h ctx) =
      Measure.sum (fun a : OriginalStoppedBlackGraftIndex ctx.val =>
        (WP.V5.BC.angleVolume (ctx.val.plug .nil)).restrict (originalStoppedBlackGraftFibre h ctx a)) := by
  let μ := WP.V5.BC.angleVolume (ctx.val.plug .nil)
  let S := halfStoppedPrefixCell h ctx
  let T := ⋃ a, originalStoppedBlackGraftFibre h ctx a
  have hSub : T ⊆ S := by
    intro y hy
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hy
    exact (originalStoppedBlackGraftFibre_domain h ctx a y ha).1
  have hAE : ∀ᵐ y ∂μ.restrict S, y ∈ T := by
    filter_upwards [ae_original_stopped_blackGraft_domain_cover h ctx] with y hy
    obtain ⟨s,red,children,i,hi,hNil,hRed,hCtx,hs,hmem⟩ := hy
    let a : OriginalStoppedBlackGraftIndex ctx.val := ⟨s,red,children,i,hi,hNil,hRed,hCtx⟩
    exact Set.mem_iUnion.mpr ⟨a,hmem⟩
  have hEq : S =ᵐ[μ] T := by
    filter_upwards [(ae_restrict_iff' (measurableSet_halfStoppedPrefixCell h ctx)).mp hAE] with y hy
    exact propext ⟨hy,fun h => hSub h⟩
  rw [Measure.restrict_congr_set hEq]
  exact Measure.restrict_iUnion (originalStoppedBlackGraftFibre_disjoint h ctx)
    (measurableSet_originalStoppedBlackGraftFibre h ctx)

end WP.V5.Brownian.BC.OrdinaryOffspring
