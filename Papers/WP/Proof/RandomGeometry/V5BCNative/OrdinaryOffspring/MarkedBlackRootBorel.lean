import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.MarkedBlackRoot
import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.AngleTree
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootCone.Boundary
import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.ActualTreeProbabilities
import Mathlib.Probability.ConditionalProbability

/-! Finite-cell measurability of the literal marked black root, with the
saved original interval of spine steps and all its cut decisions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open MeasureTheory Set
namespace WP.V5.Brownian.BC.OrdinaryOffspring

open WP.V5.Brownian.BC.Geometry Common
open VertexRoot hiding halfType
open ComponentPruning ComponentPatch CodeCoordinates
open TerminalStability TerminalPort TerminalPortIndex FirstRecordExact FixedCutProduct

private theorem measurable_sigma_prod {J A Y : Type*} {B : J → Type*}
    [Countable J] [∀ j, MeasurableSpace (B j)] [MeasurableSpace A] [MeasurableSpace Y]
    (f : Sigma B × A → Y)
    (hf : ∀ j, Measurable (fun x : B j × A => f (⟨j,x.1⟩,x.2))) : Measurable f := by
  classical
  have hm (i : J) :
      MeasurableEmbedding (fun x : B i => (⟨i,x⟩ : Sigma B)) := by
    have hInj : Function.Injective (fun x : B i => (⟨i,x⟩ : Sigma B)) :=
      fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
    refine ⟨hInj,WP.V5.BC.measurable_sigma_inclusion i,?_⟩
    intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro j
    change MeasurableSet ((Sigma.mk j) ⁻¹' ((Sigma.mk i) '' s))
    by_cases h : j = i
    · subst j
      simpa only [Set.preimage_image_eq _ hInj] using hs
    · have he : (Sigma.mk j) ⁻¹' ((Sigma.mk i) '' s) = ∅ := by
        ext x
        simp only [mem_preimage,mem_image,mem_empty_iff_false,iff_false]
        rintro ⟨y,_,hy⟩
        exact h (congrArg Sigma.fst hy).symm
      rw [he]
      exact MeasurableSet.empty
  intro s hs
  have he : f ⁻¹' s = ⋃ j, (fun x : B j × A => (⟨j,x.1⟩,x.2)) ''
      ((fun x : B j × A => f (⟨j,x.1⟩,x.2)) ⁻¹' s) := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_image]
    constructor
    · intro hx
      exact ⟨x.1.1,(x.1.2,x.2),hx,by rcases x with ⟨⟨j,v⟩,a⟩; rfl⟩
    · rintro ⟨j,y,hy,rfl⟩
      exact hy
  rw [he]
  apply MeasurableSet.iUnion
  intro j
  exact ((hm j).prodMap MeasurableEmbedding.id).measurableSet_image.mpr (hf j hs)

local instance (s : Shape) : MeasurableSpace (LeafNodeIndex s) := ⊤
local instance (s : Shape) : MeasurableSingletonClass (LeafNodeIndex s) := ⟨fun _ => trivial⟩
local instance instMeasurableSpaceListBool_wPFormalization : MeasurableSpace (List Bool) := ⊤
local instance instMeasurableSingletonClassListBool_wPFormalization : MeasurableSingletonClass (List Bool) := ⟨fun _ => trivial⟩

local instance (s : Shape) : MeasurableSpace (Option (LeafNodeIndex s)) := ⊤
local instance (s : Shape) : MeasurableSingletonClass (Option (LeafNodeIndex s)) :=
  ⟨fun _ => trivial⟩

private abbrev CropData := Σ s : Shape, Coordinates s × Option (LeafNodeIndex s)

private theorem measurable_joinCropData :
    Measurable (fun p : CropData × (CropData × (ℝ × ℝ)) =>
      joinCropData p.2.2 p.1 p.2.1) := by
  apply measurable_sigma_prod
  intro l
  suffices h : Measurable (fun p : CropData ×
      ((Coordinates l × Option (LeafNodeIndex l)) × (ℝ × ℝ)) =>
        joinCropData p.2.2 ⟨l,p.2.1⟩ p.1) by
    exact h.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
  apply measurable_sigma_prod
  intro r
  let a := Coordinates l × Option (LeafNodeIndex l)
  let b := Coordinates r × Option (LeafNodeIndex r)
  let phi (p : b × (a × (ℝ × ℝ))) :=
    (WP.V5.BC.splitBranch l r).symm (p.2.2,p.2.1.1,p.1.1)
  let choose (p : Option (LeafNodeIndex l) × Option (LeafNodeIndex r)) :
      Option (LeafNodeIndex (.node () l r)) :=
    match p.1 with
    | some j => some (Sum.inl j)
    | none => p.2.map Sum.inr
  have hp : Measurable phi := (WP.V5.BC.splitBranch l r).symm.measurable.comp
    (measurable_snd.snd.prodMk (measurable_snd.fst.fst.prodMk measurable_fst.fst))
  have hChoose : Measurable choose := measurable_of_countable choose
  change Measurable (fun p : b × (a × (ℝ × ℝ)) => joinCropData p.2.2 ⟨l,p.2.1⟩ ⟨r,p.1⟩)
  have he : (fun p : b × (a × (ℝ × ℝ)) => joinCropData p.2.2 ⟨l,p.2.1⟩ ⟨r,p.1⟩) =
      (fun p => (⟨BinaryTree.node () l r, phi p, choose (p.2.1.2,p.1.2)⟩ : CropData)) := by
    funext p
    cases hRed : p.2.1.2 <;> simp only [joinCropData,phi,choose,hRed]
  rw [he]
  exact (WP.V5.BC.measurable_sigma_inclusion (BinaryTree.node () l r)).comp
    (hp.prodMk (hChoose.comp (measurable_snd.fst.snd.prodMk measurable_fst.snd)))

/-- The closed incoming cut test is Borel on a complete native finite angle cell. -/
theorem measurableSet_incoming_angle (s : Shape) :
    MeasurableSet {x : Coordinates s | incomingNonobtuse (decode s x)} := by
  cases s with
  | nil => exact MeasurableSet.univ
  | node u l r =>
    cases u
    change MeasurableSet {x : Coordinates (.node () l r) |
      Real.pi / 2 ≤ (firstAngles l r x).1 + (firstAngles l r x).2}
    exact measurableSet_le measurable_const
      ((WP.V5.BC.measurable_firstAngles l r).fst.add (WP.V5.BC.measurable_firstAngles l r).snd)

private theorem measurable_cropData_decode (s : Shape) :
    Measurable (fun x : Coordinates s => cropData (crop (decode s x))) := by
  classical
  induction s with
  | nil =>
    change Measurable (fun _ : Coordinates .nil => cropData CroppedTree.redLeaf)
    exact measurable_const
  | node u l r hl hr =>
    cases u
    let A := Coordinates (.node () l r)
    let ab (x : A) := firstAngles l r x
    let xL (x : A) := leftCoordinates l r x
    let xR (x : A) := rightCoordinates l r x
    let tL (x : A) := decode l (xL x)
    let tR (x : A) := decode r (xR x)
    have hA : Measurable ab := WP.V5.BC.measurable_firstAngles l r
    have hL : Measurable xL := WP.V5.BC.measurable_leftCoordinates l r
    have hR : Measurable xR := WP.V5.BC.measurable_rightCoordinates l r
    have hCutL : MeasurableSet {x : A | cutAt (ab x).1 (tL x)} :=
      (measurableSet_le hA.fst measurable_const).inter (hL (measurableSet_incoming_angle l))
    have hCutR : MeasurableSet {x : A | cutAt (ab x).2 (tR x)} :=
      (measurableSet_le hA.snd measurable_const).inter (hR (measurableSet_incoming_angle r))
    let left (x : A) := if cutAt (ab x).1 (tL x) then cropData (CroppedTree.blackLeaf .nil)
      else cropData (crop (tL x))
    let right (x : A) := if cutAt (ab x).2 (tR x) then cropData (CroppedTree.blackLeaf .nil)
      else cropData (crop (tR x))
    have hML : Measurable left := Measurable.ite hCutL measurable_const (hl.comp hL)
    have hMR : Measurable right := Measurable.ite hCutR measurable_const (hr.comp hR)
    have he (x : A) : cropData (crop (decode (.node () l r) x)) =
        joinCropData (ab x) (left x) (right x) := by
      change cropData (.cubic (ab x)
        (if cutAt (ab x).1 (tL x) then .blackLeaf (tL x) else crop (tL x))
        (if cutAt (ab x).2 (tR x) then .blackLeaf (tR x) else crop (tR x))) = _
      rw [cropData_cubic]
      simp only [left,right]
      split_ifs <;> rfl
    simp_rw [he]
    exact measurable_joinCropData.comp (hML.prodMk (hMR.prodMk hA))

private theorem measurable_cropData_sibling : Measurable (fun s : SpineStep => cropData (siblingCrop s)) := by
  classical
  have hCut : MeasurableSet {s : SpineStep | cutAt (finiteType s) (decode (sideTree s).1 (sideTree s).2)} := by
    have hIn : MeasurableSet {t : FiniteTree | incomingNonobtuse (decode t.1 t.2)} := by
      apply MeasurableSpace.measurableSet_iInf.mpr
      exact measurableSet_incoming_angle
    exact (measurableSet_le measurable_snd.fst.fst measurable_const).inter (measurable_snd.snd hIn)
  have hCrop : Measurable (fun t : FiniteTree => cropData (crop (decode t.1 t.2))) :=
    WP.V5.BC.measurable_sigma_sections _ measurable_cropData_decode
  have he (s : SpineStep) : cropData (siblingCrop s) =
      if cutAt (finiteType s) (decode (sideTree s).1 (sideTree s).2) then
        cropData (CroppedTree.blackLeaf .nil)
      else cropData (crop (decode (sideTree s).1 (sideTree s).2)) := by
    dsimp only [siblingCrop]
    split_ifs <;> rfl
  simp_rw [he]
  exact Measurable.ite hCut measurable_const (hCrop.comp measurable_snd.snd)

private theorem measurable_extendFrame_cropData {α : Type*} [MeasurableSpace α]
    (s : α → SpineStep) (hs : Measurable s) (b : α → BlackContext)
    (hb : Measurable (fun a => cropData ((b a).fill .nil))) :
    Measurable (fun a => cropData ((extendFrame (s a) (b a)).fill .nil)) := by
  classical
  let head (a : α) := cropData (siblingCrop (s a))
  let tail (a : α) := cropData ((b a).fill .nil)
  have hHead : Measurable head := measurable_cropData_sibling.comp hs
  have hTail : Measurable tail := hb
  have hB : Measurable (fun a => (s a).1) := hs.fst
  have hV : Measurable (fun a => finiteType (s a)) := hs.snd.fst.fst
  have hW : Measurable (fun a => continuationType (s a)) := hs.snd.fst.snd
  have he (a : α) : cropData ((extendFrame (s a) (b a)).fill .nil) =
      if (s a).1 then joinCropData (continuationType (s a),finiteType (s a)) (tail a) (head a)
      else joinCropData (finiteType (s a),continuationType (s a)) (head a) (tail a) := by
    unfold extendFrame
    split_ifs <;> exact cropData_cubic ..
  simp_rw [he]
  exact Measurable.ite (hB (measurableSet_singleton true))
    (measurable_joinCropData.comp (hTail.prodMk (hHead.prodMk (hW.prodMk hV))))
    (measurable_joinCropData.comp (hHead.prodMk (hTail.prodMk (hV.prodMk hW))))

private theorem measurable_parentFrame_cropData (n : ℕ) :
    Measurable (fun p : PrefixData (n+1) => cropData ((parentFrame n p).fill .nil)) := by
  induction n with
  | zero =>
    simp only [parentFrame_zero]
    exact measurable_extendFrame_cropData _ (measurable_pi_apply 0) _ measurable_const
  | succ n ih =>
    simp only [parentFrame_succ]
    have hTail : Measurable (fun p : PrefixData (n+2) => fun j : Fin (n+1) => p j.succ) :=
      Measurable.of_eval (fun j => measurable_pi_apply j.succ)
    exact measurable_extendFrame_cropData _ (measurable_pi_apply 0) _ (ih.comp hTail)


private theorem measurable_countable_prod {J A Y : Type*} [Countable J] [MeasurableSpace J]
    [MeasurableSingletonClass J] [MeasurableSpace A] [MeasurableSpace Y] (f : J × A → Y)
    (hf : ∀ j, Measurable (fun a => f (j,a))) : Measurable f := by
  intro s hs
  have hSet : f ⁻¹' s = ⋃ j : J, {j} ×ˢ ((fun a => f (j,a)) ⁻¹' s) := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_prod,mem_singleton_iff]
    constructor
    · exact fun hx => ⟨x.1,rfl,hx⟩
    · rintro ⟨j,rfl,h⟩
      exact h
  rw [hSet]
  exact MeasurableSet.iUnion (fun j => (measurableSet_singleton j).prod (hf j hs))

private def blackPatch (s : Shape) (r : Option (LeafNodeIndex s)) : PatchShape :=
  ⟨s,r.map Sum.inr⟩

private theorem embedLeafNode_inj (s : Shape) : Function.Injective (embedLeafNode s) := by
  induction s with
  | nil => exact fun _ _ h => h
  | node u l r hl hr =>
    cases u
    intro i j h
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg Sum.inl (hl (Sum.inl.inj (Sum.inr.inj h)))
    · exact (Sum.inl_ne_inr (Sum.inr.inj h)).elim
    · exact (Sum.inr_ne_inl (Sum.inr.inj h)).elim
    · exact congrArg Sum.inr (hr (Sum.inr.inj (Sum.inr.inj h)))

private theorem marked_port_inj (p : PatchShape) :
    Function.Injective (fun j : BlackOffspringPort p => vertexAddress p.shape (embedLeaf p.shape j.val.val)) := by
  intro ⟨⟨i,hi⟩,hi'⟩ ⟨⟨j,hj⟩,hj'⟩ h
  apply Subtype.ext
  apply Subtype.ext
  cases i with
  | inl i =>
    cases i
    exact (hi' rfl).elim
  | inr i =>
    cases j with
    | inl j =>
      cases j
      exact (hj' rfl).elim
    | inr j =>
      change some (nodeAddress p.shape (embedLeafNode p.shape i)) =
        some (nodeAddress p.shape (embedLeafNode p.shape j)) at h
      exact congrArg Sum.inr (embedLeafNode_inj p.shape (nodeAddress_injective p.shape (Option.some.inj h)))


/-- A finite original leaf remains identifiable by its original node. -/
theorem blackPatch_embedLeafNode_injective (s : Shape) : Function.Injective (embedLeafNode s) :=
  embedLeafNode_inj s

/-- True black offspring marks are identified by their actual boundary addresses. -/
theorem blackOffspringPort_address_injective (p : PatchShape) :
    Function.Injective (fun j : BlackOffspringPort p => vertexAddress p.shape (embedLeaf p.shape j.val.val)) :=
  marked_port_inj p

private def readMutantMark (s : Shape) (r : Option (LeafNodeIndex s)) (a : List Bool) :
    Option (BlackOffspringPort (blackPatch s r)) := by
  classical
  exact if h : ∃ j : BlackOffspringPort (blackPatch s r),
      vertexAddress s (embedLeaf s j.val.val) = some a then some (Classical.choose h) else none

private def readBlackCut (d : CropData) (a : List Bool) : Option BlackMutantRootSeed :=
  (readMutantMark d.1 d.2.2 a).map (fun j => ⟨blackPatch d.1 d.2.2,d.2.1,j⟩)

private theorem measurable_readBlackCut :
    Measurable (fun q : CropData × List Bool => readBlackCut q.1 q.2) := by
  apply measurable_sigma_prod
  intro s
  let J := Option (LeafNodeIndex s) × List Bool
  let f (q : J × Coordinates s) : Option BlackMutantRootSeed :=
    (readMutantMark s q.1.1 q.1.2).map (fun j => ⟨blackPatch s q.1.1,q.2,j⟩)
  have hf : Measurable f := by
    apply measurable_countable_prod
    intro q
    dsimp only [f]
    cases h : readMutantMark s q.1 q.2 with
    | none => exact measurable_const
    | some i =>
      exact measurable_some.comp ((WP.V5.BC.measurable_sigma_inclusion (blackPatch s q.1)).comp
        (measurable_id.prodMk measurable_const))
  exact hf.comp ((measurable_fst.snd.prodMk measurable_snd).prodMk measurable_fst.fst)

private theorem readBlackCut_parentFrame (q : CutRecord) :
    let b := parentFrame q.1 q.2
    readBlackCut (cropData (b.fill .nil)) b.address = some (blackMutantAtFirstCut q) := by
  classical
  intro b
  let c := b.fill .nil
  let j := (blackMutantAtFirstCut q).2.2
  have hj : vertexAddress (skeletonCell c).1 (embedLeaf (skeletonCell c).1 j.val.val) =
      some b.address := blackMutantAtFirstCut_address q
  have he : readMutantMark (skeletonCell c).1 (firstRed c) b.address = some j := by
    unfold readMutantMark
    split
    · rename_i h
      exact congrArg some (marked_port_inj _ ((Classical.choose_spec h).trans hj.symm))
    · rename_i h
      exact (h ⟨j,hj⟩).elim
  change (readMutantMark (skeletonCell c).1 (firstRed c) b.address).map _ =
    some (blackMutantAtFirstCut q)
  rw [he]
  rfl

/-- The exact marked projection of the original ordinary first-cut record is Borel.
The marked port is the stored address and no real angle is discarded. -/
theorem measurable_blackMutantAtFirstCut : Measurable blackMutantAtFirstCut := by
  have hSome : Measurable (fun q : CutRecord => some (blackMutantAtFirstCut q)) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro n
    have hPath : Measurable (fun p : PrefixData (n+1) => (parentFrame n p).address) := by
      simp_rw [parentFrame_address]
      have h : Measurable (fun p : PrefixData (n+1) => fun j : Fin (n+1) => (p j).1) :=
        Measurable.of_eval (fun j => (measurable_pi_apply j).fst)
      exact (measurable_of_countable (f := fun a : Fin (n+1) → Bool => List.ofFn (fun j => !(a j)))).comp h
    have h : Measurable (fun p : PrefixData (n+1) =>
        readBlackCut (cropData ((parentFrame n p).fill .nil)) (parentFrame n p).address) :=
      measurable_readBlackCut.comp ((measurable_parentFrame_cropData n).prodMk hPath)
    have he (p : PrefixData (n+1)) :
        readBlackCut (cropData ((parentFrame n p).fill .nil)) (parentFrame n p).address =
          some (blackMutantAtFirstCut ⟨n,p⟩) :=
      readBlackCut_parentFrame (⟨n,p⟩ : CutRecord)
    change Measurable (fun p : PrefixData (n+1) => some (blackMutantAtFirstCut ⟨n,p⟩))
    simpa only [he] using h
  let step : SpineStep := (false,(0,0),(⟨.nil,fun i => Fin.elim0 i⟩ : FiniteTree))
  let d := blackMutantAtFirstCut ⟨0,fun _ => step⟩
  exact (measurable_option_rec d id measurable_id).comp hSome

open RootCone SourceTail

/-- The genuine marked black-root angles and the original surviving
whole half-type trajectory have the first-cut product law. -/
theorem blackMutantAtFirstCut_whole_successor (S : SourceFamily) (T : ClassicalSpineSource halfType) :
    (recordedCutLaw halfType T).map (Prod.map blackMutantAtFirstCut id) =
      ((cutRecordMeasure halfType).map blackMutantAtFirstCut).prod
        (sourceTrajectoryLaw halfType (S halfType)) := by
  let _ := cutRecordMeasure_probability S halfType T
  let _ : IsProbabilityMeasure (sourceTrajectoryLaw halfType (S halfType)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr (S halfType).isProbability
  rw [recordedCutLaw_product S, ←Measure.map_prod_map _ _ measurable_blackMutantAtFirstCut measurable_id,
    Measure.map_id]


open scoped ENNReal
open CoefficientRoot

private theorem angleVolume_root_half_boundary_null (l r : Shape) :
    angleVolume (.node () l r) {x | (firstAngles l r x).1 + (firstAngles l r x).2 = Real.pi / 2} = 0 := by
  let C := (angleBoundary (Real.pi/2)) ×ˢ (univ : Set (Coordinates l × Coordinates r))
  have hC : MeasurableSet C := (measurableSet_angleBoundary _).prod MeasurableSet.univ
  have hMap := (WP.V5.BC.measurePreserving_splitBranch l r).map_eq
  have hMeas := (WP.V5.BC.splitBranch l r).measurable
  have he : (WP.V5.BC.splitBranch l r) ⁻¹' C =
      {x | (firstAngles l r x).1 + (firstAngles l r x).2 = Real.pi / 2} := by
    ext x
    simp only [C,mem_preimage,WP.V5.BC.splitBranch_apply,mem_prod,mem_univ,and_true,angleBoundary,
      mem_ofPred_eq]
    rfl
  rw [← he,←Measure.map_apply hMeas hC]
  change ((WP.V5.BC.angleVolume (.node () l r)).map (WP.V5.BC.splitBranch l r)) C = 0
  rw [hMap]
  dsimp only [C]
  rw [Measure.prod_prod, volume_angleBoundary, zero_mul]

/-- A genuine closed incoming black cut restricts one finite angular
cell exactly to the original ordinary half-type volume, including the nil cell. -/
theorem angleCell_restrict_incoming_half (θ : SpineType) (hθ : θ.val ≤ Real.pi/2)
    (s : Shape) : (cellMeasure θ.val s).restrict {x | incomingNonobtuse (decode s x)} =
      cellMeasure (Real.pi/2) s := by
  rw [cellMeasure,Measure.restrict_restrict (measurableSet_incoming_angle s),cellMeasure]
  apply Measure.restrict_congr_set
  cases s with
  | nil =>
    refine Filter.Eventually.of_forall (fun x => ?_)
    apply propext
    change (True ∧ (0 ≤ θ.val ∧ θ.val < Real.pi)) ↔ 0 ≤ Real.pi/2 ∧ Real.pi/2 < Real.pi
    exact ⟨fun _ => ⟨by positivity,by linarith [Real.pi_pos]⟩, fun _ => ⟨trivial,θ.property⟩⟩
  | node u l r =>
    cases u
    have hAE : ∀ᵐ x ∂angleVolume (.node () l r),
        (firstAngles l r x).1 + (firstAngles l r x).2 ≠ Real.pi/2 :=
      ae_iff.mpr (by simpa only [not_not] using angleVolume_root_half_boundary_null l r)
    filter_upwards [hAE] with x hx
    apply propext
    change (Real.pi/2 ≤ (firstAngles l r x).1 + (firstAngles l r x).2 ∧
      Admissible θ.val (.node () l r) x) ↔ Admissible (Real.pi/2) (.node () l r) x
    rw [Admissible,Admissible]
    constructor
    · rintro ⟨ha,_,_,_,hb,hL,hR⟩
      exact ⟨by positivity,by linarith [Real.pi_pos], lt_of_le_of_ne ha hx.symm, hb,hL,hR⟩
    · rintro ⟨_,_,ha,hb,hL,hR⟩
      exact ⟨ha.le,θ.property.1,θ.property.2,hθ.trans_lt ha,hb,hL,hR⟩

/-- On a genuine finite ordinary branch, the closed nonobtuse incoming
cut changes the entire conditional angle-tree measure to the ordinary
pi/2 law. The proportionality factor is precisely the original one;
all descendants and the nil branch are included. -/
theorem criticalTreeMeasure_restrict_black_incoming (θ : SpineType) (hθ : θ.val ≤ Real.pi/2) :
    (criticalTreeMeasure θ.val).restrict {t | incomingNonobtuse (decode t.1 t.2)} =
      (ENNReal.ofReal (Fcrit (Real.pi/2)) / ENNReal.ofReal (Fcrit θ.val)) •
        criticalTreeMeasure (Real.pi/2) := by
  let C : Set FiniteTree := {t | incomingNonobtuse (decode t.1 t.2)}
  have hC : MeasurableSet C := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    exact measurableSet_incoming_angle
  have hF : ENNReal.ofReal (Fcrit (Real.pi/2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (criticalF_native_pos _ ⟨by positivity,by linarith [Real.pi_pos]⟩)).ne'
  rw [criticalTreeMeasure,criticalTreeMeasure,
    Measure.restrict_smul,Measure.restrict_sum _ hC,smul_smul]
  have hScale : ENNReal.ofReal (Fcrit (Real.pi/2)) / ENNReal.ofReal (Fcrit θ.val) *
      (ENNReal.ofReal (Fcrit (Real.pi/2)))⁻¹ = (ENNReal.ofReal (Fcrit θ.val))⁻¹ := by
    rw [div_eq_mul_inv,mul_right_comm,ENNReal.mul_inv_cancel hF ENNReal.ofReal_ne_top,one_mul]
  rw [hScale]
  congr 1
  apply congrArg Measure.sum
  funext s
  rw [Measure.restrict_smul,Measure.restrict_map (WP.V5.BC.measurable_sigma_inclusion s) hC]
  change ENNReal.ofReal xiCrit ^ s.numLeaves •
      ((cellMeasure θ.val s).restrict {x | incomingNonobtuse (decode s x)}).map (Sigma.mk s) = _
  rw [angleCell_restrict_incoming_half θ hθ s]

open scoped ProbabilityTheory

/-- In a finite side branch actually selected by a cut at the given
parent angle, the conditioned law of the complete original branch is
the ordinary critical half-type law. -/
theorem criticalTreeMeasure_conditioned_black_incoming (θ : SpineType) (hθ : θ.val ≤ Real.pi/2) :
    (criticalTreeMeasure θ.val)[|{t | incomingNonobtuse (decode t.1 t.2)}] =
      criticalTreeMeasure (Real.pi/2) := by
  let C : Set FiniteTree := {t | incomingNonobtuse (decode t.1 t.2)}
  let q := ENNReal.ofReal (Fcrit (Real.pi/2)) / ENNReal.ofReal (Fcrit θ.val)
  have hEq : (criticalTreeMeasure θ.val).restrict C = q • criticalTreeMeasure (Real.pi/2) :=
    criticalTreeMeasure_restrict_black_incoming θ hθ
  let _ := CriticalNormalization.actual_criticalTreeMeasure_probability (Real.pi/2) halfType.property
  have hF (φ : SpineType) : ENNReal.ofReal (Fcrit φ.val) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (criticalF_native_pos _ ⟨φ.property.1,φ.property.2.le⟩)).ne'
  have hq : q ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hF halfType,ENNReal.ofReal_ne_top⟩
  have hqt : q ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top (hF θ)
  have hMass : criticalTreeMeasure θ.val C = q := by
    rw [← Measure.restrict_apply_univ, hEq, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  change (criticalTreeMeasure θ.val C)⁻¹ • (criticalTreeMeasure θ.val).restrict C = _
  rw [hMass,hEq,smul_smul,ENNReal.inv_mul_cancel hq hqt,one_smul]

open scoped BigOperators

/-- For the finite side forest, these local cut tests preserve the
full independent branch coordinates. The mass of the accepted event
is the product of the individual ordinary half-type factors. -/
theorem criticalForestMeasure_restrict_black_incoming {ι : Type*} [Fintype ι]
    (θ : ι → SpineType) (hθ : ∀ i, (θ i).val ≤ Real.pi/2) :
    let P := Measure.pi (fun i => criticalTreeMeasure (θ i).val)
    let U := Measure.pi (fun _ : ι => criticalTreeMeasure (Real.pi/2))
    let C : Set (ι → FiniteTree) := {t | ∀ i, incomingNonobtuse (decode (t i).1 (t i).2)}
    P.restrict C = (∏ i, ENNReal.ofReal (Fcrit (Real.pi/2)) / ENNReal.ofReal (Fcrit (θ i).val)) • U := by
  intro P U C
  let _ (i : ι) := CriticalNormalization.actual_criticalTreeMeasure_probability (θ i).val (θ i).property
  let _ := CriticalNormalization.actual_criticalTreeMeasure_probability (Real.pi/2) halfType.property
  let A : Set FiniteTree := {t | incomingNonobtuse (decode t.1 t.2)}
  have hSet : C = univ.pi (fun _ => A) := by
    ext t
    simp only [mem_univ_pi, C, A, mem_ofPred_eq]
  have h (i : ι) := criticalTreeMeasure_restrict_black_incoming (θ i) (hθ i)
  rw [hSet]
  change (Measure.pi (fun i => criticalTreeMeasure (θ i).val)).restrict _ = _
  rw [Measure.restrict_pi_pi]
  have hh (i : ι) : (criticalTreeMeasure (θ i).val).restrict A =
      (ENNReal.ofReal (Fcrit (Real.pi/2)) / ENNReal.ofReal (Fcrit (θ i).val)) •
        criticalTreeMeasure (Real.pi/2) := h i
  simp_rw [hh]
  let q (i : ι) := ENNReal.ofReal (Fcrit (Real.pi/2)) / ENNReal.ofReal (Fcrit (θ i).val)
  have hF (φ : SpineType) : ENNReal.ofReal (Fcrit φ.val) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (criticalF_native_pos _ ⟨φ.property.1,φ.property.2.le⟩)).ne'
  let _ (i : ι) : IsFiniteMeasure (q i • criticalTreeMeasure (Real.pi/2)) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
        exact lt_top_iff_ne_top.mpr (ENNReal.div_ne_top ENNReal.ofReal_ne_top (hF (θ i)))⟩
  change Measure.pi (fun i => q i • criticalTreeMeasure (Real.pi/2)) = (∏ i, q i) • U
  apply Measure.pi_eq
  intro t _
  change ((∏ i, q i) • Measure.pi (fun _ : ι => criticalTreeMeasure (Real.pi/2))) (univ.pi t) =
    ∏ i, (q i • criticalTreeMeasure (Real.pi/2)) (t i)
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [Measure.smul_apply,smul_eq_mul, Finset.prod_mul_distrib]

private abbrev OtherBlackChild (p : PatchShape) (i : BlackOffspringPort p) :=
  {j : BlackOffspringPort p // j ≠ i}

local instance (p : PatchShape) (i : BlackOffspringPort p) :
    Fintype (OtherBlackChild p i) := Fintype.ofFinite _

/-- The original angular coefficient and the entire ordinary finite side
forest have the same red-leaf weight as the retained first-cut prefix.
The missing incoming stub and the distinguished child each remove one
black port, yielding the precise exponent K-2 and its cancellation. -/
theorem black_root_side_shape_weight (p : PatchShape) (hp : ¬ RootPortRed p)
    (i : BlackOffspringPort p) (children : OtherBlackChild p i → Shape) :
    patchWeight p *
      (∏ j, ENNReal.ofReal xiCrit ^ (children j).numLeaves / ENNReal.ofReal ordinaryQ) =
        ENNReal.ofReal xiCrit ^ (redBit p + ∑ j, (children j).numLeaves) := by
  classical
  have hCount : Fintype.card (OtherBlackChild p i) = blackPorts p - 2 := by
    rw [Fintype.card_subtype_compl (fun j : BlackOffspringPort p => j = i),
      Fintype.card_subtype_eq, card_blackOffspringPort p hp]
    omega
  have hK : 2 ≤ blackPorts p := by
    have h := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [card_blackOffspringPort p hp] at h
    omega
  have hCast : (blackPorts p : ℤ) - 2 = (Fintype.card (OtherBlackChild p i) : ℤ) := by
    rw [hCount,Int.ofNat_sub hK]
    norm_num
  have hQ : 0 < ordinaryQ := by
    change 0 < Fcrit (Real.pi/2)
    exact criticalF_native_pos _ ⟨by positivity,by linarith [Real.pi_pos]⟩
  have hQ₀ : ENNReal.ofReal ordinaryQ ≠ 0 := (ENNReal.ofReal_pos.mpr hQ).ne'
  have hXi : 0 ≤ xiCrit := criticalXi_native_pos.le
  have hPow : (ENNReal.ofReal ordinaryQ) ^ (Fintype.card (OtherBlackChild p i)) =
      ∏ _ : OtherBlackChild p i, ENNReal.ofReal ordinaryQ := by
    rw [Finset.prod_const,Finset.card_univ]
  rw [patchWeight,hCast,zpow_natCast,ENNReal.ofReal_mul (pow_nonneg hXi _),
    ENNReal.ofReal_pow hXi,ENNReal.ofReal_pow hQ.le,hPow,mul_assoc, ← Finset.prod_mul_distrib]
  have he (j : OtherBlackChild p i) :
      ENNReal.ofReal ordinaryQ *
          (ENNReal.ofReal xiCrit ^ (children j).numLeaves / ENNReal.ofReal ordinaryQ) =
        ENNReal.ofReal xiCrit ^ (children j).numLeaves := by
    rw [div_eq_mul_inv,mul_left_comm,ENNReal.mul_inv_cancel hQ₀ ENNReal.ofReal_ne_top,mul_one]
  simp_rw [he]
  rw [pow_add,Finset.prod_pow_eq_pow_sum]

/-- Exact weight of the complete actual side forest, retaining the
original red count and all genuine finite branch sizes. -/
theorem black_root_side_forest_weight (p : PatchShape) (hp : ¬ RootPortRed p)
    (i : BlackOffspringPort p) (children : OtherBlackChild p i → FiniteTree) :
    patchWeight p *
      (∏ j, ENNReal.ofReal xiCrit ^ (children j).1.numLeaves / ENNReal.ofReal ordinaryQ) =
        ENNReal.ofReal xiCrit ^ (redBit p + ∑ j, (children j).1.numLeaves) :=
  black_root_side_shape_weight p hp i (fun j => (children j).1)

end WP.V5.Brownian.BC.OrdinaryOffspring
