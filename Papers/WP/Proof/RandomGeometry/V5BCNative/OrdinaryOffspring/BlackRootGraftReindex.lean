import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftHalf

/-! Reindex the original stopped joint law by the marked retained angular
shape and its exact complete side-tree shapes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot hiding halfType
open Common ComponentPruning FirstRecordExact FixedCutProduct
open WP.V5.Brownian.BC.Geometry

/-- Native data of one physically nontrivial ordinary marked root and all
complete original child shapes. The stopped context is determined by them. -/
structure OrdinaryBlackGraftShape where
  skeleton : Shape
  red : Option (LeafNodeIndex skeleton)
  children : LeafNodeIndex skeleton → Shape
  mark : LeafNodeIndex skeleton
  markBlack : red ≠ some mark
  markNil : children mark = .nil
  redNil : ∀ i, red = some i → children i = .nil
  nontrivial : skeleton ≠ .nil

private abbrev StoppedShapeIndex := Σ h : ℕ, Σ c : WP.V5.BC.PrefixIndex (h+1),
  OriginalStoppedBlackGraftIndex c.val

private def forgetStoppedShapeContext (a : StoppedShapeIndex) : OrdinaryBlackGraftShape := by
  let d := a.2.2
  refine ⟨d.skeleton,d.red,d.children,d.mark,d.markBlack,d.markNil,d.redNil,?_⟩
  intro he
  have hc (s : Shape) (t : LeafNodeIndex s → Shape) (i : LeafNodeIndex s) (h : s = .nil) :
      (graftLeafPrefix s t i).depth = 0 := by
    subst s
    rfl
  have hp := congrArg WP.V5.BC.PrefixContext.depth d.context
  rw [a.2.1.property,hc _ _ _ he] at hp
  omega

/-- Reindex the exact original stopped contexts by their retained shape,
true mark and full original side-shape family. -/
def originalStoppedBlackGraft_reindex : StoppedShapeIndex ≃ OrdinaryBlackGraftShape :=
  Equiv.ofBijective forgetStoppedShapeContext (by
    constructor
    · rintro ⟨h,c,⟨s,red,children,mark,hBlack,hNil,hRed,hCtx⟩⟩
        ⟨h',c',⟨s',red',children',mark',hBlack',hNil',hRed',hCtx'⟩⟩ he
      have hs : s = s' := congrArg OrdinaryBlackGraftShape.skeleton he
      subst s'
      have hData := congrArg (fun d : OrdinaryBlackGraftShape =>
        (⟨d.skeleton,d.red,d.mark,d.children⟩ :
          Σ s : Shape, Option (LeafNodeIndex s) × LeafNodeIndex s × (LeafNodeIndex s → Shape))) he
      have hd : (red,mark,children) = (red',mark',children') := eq_of_heq (Sigma.mk.inj hData).2
      have hr : red = red' := congrArg Prod.fst hd
      have hm : mark = mark' := congrArg (fun d => d.2.1) hd
      have ht : children = children' := congrArg (fun d => d.2.2) hd
      subst red'
      subst mark'
      subst children'
      have hctx : c.val = c'.val := hCtx.trans hCtx'.symm
      have hh' : h+1 = h'+1 := c.property.symm.trans
        ((congrArg WP.V5.BC.PrefixContext.depth hctx).trans c'.property)
      have hh : h = h' := by omega
      subst h'
      have hc : c = c' := Subtype.ext hctx
      subst c'
      rfl
    · intro a
      let ctx := graftLeafPrefix a.skeleton a.children a.mark
      have hd (s : Shape) (t : LeafNodeIndex s → Shape) (i : LeafNodeIndex s) (h : s ≠ .nil) :
          (graftLeafPrefix s t i).depth ≠ 0 := by
        cases s with
        | nil => exact (h rfl).elim
        | node u l r =>
          cases u
          cases i <;> simp [graftLeafPrefix,WP.V5.BC.PrefixContext.depth]
      obtain ⟨h,hh⟩ := Nat.exists_eq_succ_of_ne_zero (hd _ _ _ a.nontrivial)
      let c : WP.V5.BC.PrefixIndex (h+1) := ⟨ctx,hh⟩
      exact ⟨⟨h,c,a.skeleton,a.red,a.children,a.mark,a.markBlack,a.markNil,a.redNil,rfl⟩,rfl⟩)

private theorem halfGraftRootSide_ae_readout (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1))
    (a : OriginalStoppedBlackGraftIndex c.val) :
    let F : CutRecord → BlackMutantRootSeed × (List Bool → Option AngleTree) :=
      fun q => (blackMutantAtFirstCut q, blackSiblingAtFirstCut q)
    let e := splitStoppedBlackGraft h c a.skeleton a.children a.shape_eq
    let μ := (patchCellMeasure ⟨a.skeleton,a.red.map Sum.inr⟩).prod
      (Measure.pi fun j => cellMeasure (Real.pi/2) (a.children j))
    (F ∘ recordMk h ∘ prefixCellReadout h c ∘ e.symm) =ᵐ[μ]
      (fun z => ordinaryBlackGraftReadout a.skeleton z.1 a.red a.mark a.markBlack
        (fun j => decode (a.children j) (z.2 j))) := by
  intro F e μ
  have hμ := ordinaryBlackGraftDomain_eq_half_product a.skeleton a.red a.children a.redNil
  change _ = μ at hμ
  rw [← hμ]
  filter_upwards [ae_restrict_mem (measurableSet_ordinaryBlackGraftDomain a.skeleton a.red a.children)]
    with z hz
  let y := e.symm z
  have he : e y = z := e.apply_symm_apply z
  have hy : y ∈ e ⁻¹' ordinaryBlackGraftDomain a.skeleton a.red a.children := by
    change e y ∈ ordinaryBlackGraftDomain a.skeleton a.red a.children
    rwa [he]
  obtain ⟨hMem,hAddr,hCrop⟩ := original_stopped_blackGraft_domain h c a.skeleton a.red
    a.children a.mark a.markBlack a.markNil a.redNil a.context a.shape_eq y hy
  change crop (decode (c.val.plug .nil) y) =
    fillPatchLeaves a.skeleton (e y).1 a.red (fun j => decode (a.children j) ((e y).2 j)) at hCrop
  rw [he] at hCrop
  exact actual_blackMutant_and_allSide_projection_of_stopped_graft h c y a.skeleton z.1 a.red
    a.mark a.markBlack (fun j => decode (a.children j) (z.2 j)) hMem hAddr hCrop

private theorem halfGraftRootSide_readout (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1))
    (a : OriginalStoppedBlackGraftIndex c.val) :
    let F : CutRecord → BlackMutantRootSeed × (List Bool → Option AngleTree) :=
      fun q => (blackMutantAtFirstCut q, blackSiblingAtFirstCut q)
    let e := splitStoppedBlackGraft h c a.skeleton a.children a.shape_eq
    let μ := (patchCellMeasure ⟨a.skeleton,a.red.map Sum.inr⟩).prod
      (Measure.pi fun j => cellMeasure (Real.pi/2) (a.children j))
    μ.map (F ∘ recordMk h ∘ prefixCellReadout h c ∘ e.symm) =
      μ.map (fun z => ordinaryBlackGraftReadout a.skeleton z.1 a.red a.mark a.markBlack
        (fun j => decode (a.children j) (z.2 j))) := Measure.map_congr (halfGraftRootSide_ae_readout h c a)

/-- The context-free readout is measurable for every native half-type cell
product, because it equals the literal Borel cut readout on that product. -/
theorem aemeasurable_ordinaryBlackGraftReadout (a : OrdinaryBlackGraftShape) :
    AEMeasurable
      (fun z => ordinaryBlackGraftReadout a.skeleton z.1 a.red a.mark a.markBlack
        (fun j => decode (a.children j) (z.2 j)))
      ((patchCellMeasure ⟨a.skeleton,a.red.map Sum.inr⟩).prod
        (Measure.pi fun j => cellMeasure (Real.pi/2) (a.children j))) := by
  obtain ⟨⟨h,c,b⟩,rfl⟩ := originalStoppedBlackGraft_reindex.surjective a
  let μ := (patchCellMeasure ⟨b.skeleton,b.red.map Sum.inr⟩).prod
    (Measure.pi fun j => cellMeasure (Real.pi/2) (b.children j))
  let e := splitStoppedBlackGraft h c b.skeleton b.children b.shape_eq
  let F : CutRecord → BlackMutantRootSeed × (List Bool → Option AngleTree) :=
    fun q => (blackMutantAtFirstCut q, blackSiblingAtFirstCut q)
  have hF : Measurable F := measurable_blackMutantAtFirstCut.prodMk
    (Measurable.of_eval measurable_blackSiblingAtFirstCut)
  have hMeas : Measurable (F ∘ recordMk h ∘ prefixCellReadout h c ∘ e.symm) :=
    hF.comp ((measurable_recordMk h).comp ((measurable_prefixCellReadout h c).comp e.symm.measurable))
  change AEMeasurable (fun z => ordinaryBlackGraftReadout b.skeleton z.1 b.red b.mark b.markBlack
    (fun j => decode (b.children j) (z.2 j))) μ
  exact hMeas.aemeasurable.congr (halfGraftRootSide_ae_readout h c b)

/-- The actual joint root and full-side-forest law now has no free stopped
context index. Each term uses only its original finite marked patch and
each original complete side shape, with the exact literal leaf weight. -/
theorem original_black_root_and_sides_eq_global_graft_shapes :
    let F : CutRecord → BlackMutantRootSeed × (List Bool → Option AngleTree) :=
      fun q => (blackMutantAtFirstCut q, blackSiblingAtFirstCut q)
    (cutRecordMeasure halfType).map F =
      Measure.sum (fun a : OrdinaryBlackGraftShape =>
        (ENNReal.ofReal WP.V5.BC.criticalXi ^
            (graftLeafPrefix a.skeleton a.children a.mark).sideLeaves) •
          ((patchCellMeasure ⟨a.skeleton,a.red.map Sum.inr⟩).prod
            (Measure.pi fun j => cellMeasure (Real.pi/2) (a.children j))).map
              (fun z => ordinaryBlackGraftReadout a.skeleton z.1 a.red a.mark a.markBlack
                (fun j => decode (a.children j) (z.2 j)))) := by
  intro F
  rw [original_black_root_and_sides_eq_half_graft_cells]
  ext S hS
  simp only [Measure.sum_apply _ hS, Measure.smul_apply, smul_eq_mul,← ENNReal.tsum_mul_left]
  let g (t : StoppedShapeIndex) : ℝ≥0∞ :=
    let h := t.1
    let c := t.2.1
    let a := t.2.2
    ENNReal.ofReal WP.V5.BC.criticalXi ^ c.val.sideLeaves *
      (((patchCellMeasure ⟨a.skeleton,a.red.map Sum.inr⟩).prod
        (Measure.pi fun j => cellMeasure (Real.pi/2) (a.children j))).map
          (F ∘ recordMk h ∘ prefixCellReadout h c ∘
            (splitStoppedBlackGraft h c a.skeleton a.children a.shape_eq).symm)) S
  change (∑' h : ℕ, ∑' (c : WP.V5.BC.PrefixIndex (h+1)) (a : OriginalStoppedBlackGraftIndex c.val),
    g ⟨h,c,a⟩) = _
  have hGroup (h : ℕ) :
      (∑' (c : WP.V5.BC.PrefixIndex (h+1)) (a : OriginalStoppedBlackGraftIndex c.val), g ⟨h,c,a⟩) =
        ∑' b : (Σ c : WP.V5.BC.PrefixIndex (h+1), OriginalStoppedBlackGraftIndex c.val), g ⟨h,b⟩ :=
    (ENNReal.tsum_sigma (fun c a => g ⟨h,c,a⟩)).symm
  simp_rw [hGroup]
  rw [← ENNReal.tsum_sigma (fun h b => g ⟨h,b⟩), ← originalStoppedBlackGraft_reindex.tsum_eq]
  apply tsum_congr
  rintro ⟨h,c,a⟩
  dsimp only [g]
  rw [halfGraftRootSide_readout h c a]
  have hLeaf : c.val.sideLeaves = (graftLeafPrefix a.skeleton a.children a.mark).sideLeaves :=
    congrArg WP.V5.BC.PrefixContext.sideLeaves a.context
  rw [hLeaf]
  rfl

end WP.V5.Brownian.BC.OrdinaryOffspring
