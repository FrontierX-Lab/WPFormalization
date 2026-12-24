import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPruning.Pack
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPatch.RedPosition
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobPatchIndices
import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCPrefixCellFactorization

/-! Exact finite angle coordinates of a retained blob skeleton and all
complete trees attached to its actual original leaf positions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot ComponentPruning ComponentPatch
open WP.V5.Brownian.BC.Geometry

/-- Replace each original leaf with its specified whole finite shape.
A retained red leaf or the continuing marked port carries `.nil`. -/
def graftLeafShapes : (s : Shape) → (LeafNodeIndex s → Shape) → Shape
  | .nil, t => t ()
  | .node () l r, t => .node ()
      (graftLeafShapes l (fun i => t (Sum.inl i)))
      (graftLeafShapes r (fun i => t (Sum.inr i)))

private def moveMiddle {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] :
    A × B × C ≃ᵐ B × A × C :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl C)).trans MeasurableEquiv.prodAssoc)

private theorem measurePreserving_moveMiddle {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (a : Measure A) (b : Measure B) (c : Measure C) [SigmaFinite a] [SigmaFinite b] [SigmaFinite c] :
    MeasurePreserving moveMiddle (a.prod (b.prod c)) (b.prod (a.prod c)) :=
  (measurePreserving_prodAssoc b a c).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id c)).comp
      ((measurePreserving_prodAssoc a b c).symm MeasurableEquiv.prodAssoc))

private def separateGraftCoordinates {A B C D E : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace E] :
    A × ((B × C) × (D × E)) ≃ᵐ (A × B × D) × (C × E) :=
  ((MeasurableEquiv.refl A).prodCongr
    (MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl B).prodCongr moveMiddle).trans MeasurableEquiv.prodAssoc.symm))).trans
    MeasurableEquiv.prodAssoc.symm

private theorem measurePreserving_separateGraftCoordinates {A B C D E : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace E]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D) (e : Measure E)
    [SigmaFinite a] [SigmaFinite b] [SigmaFinite c] [SigmaFinite d] [SigmaFinite e] :
    MeasurePreserving separateGraftCoordinates
      (a.prod ((b.prod c).prod (d.prod e))) ((a.prod (b.prod d)).prod (c.prod e)) := by
  have h :=
    ((measurePreserving_prodAssoc b d (c.prod e)).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id b).prod (measurePreserving_moveMiddle c d e)).comp
        (measurePreserving_prodAssoc b c (d.prod e)))
  exact ((measurePreserving_prodAssoc a (b.prod d) (c.prod e)).symm MeasurableEquiv.prodAssoc).comp
    ((MeasurePreserving.id a).prod h)

private def nilAngleCoordinates : Coordinates (.nil : Shape) := fun i => Fin.elim0 i

private def insertNilRoot {A : Type*} [MeasurableSpace A] :
    A ≃ᵐ Coordinates (.nil : Shape) × A where
  toFun a := (nilAngleCoordinates,a)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  measurable_toFun := measurable_const.prodMk measurable_id
  measurable_invFun := measurable_snd

private theorem angleVolume_nil :
    WP.V5.BC.angleVolume (.nil : Shape) = Measure.dirac nilAngleCoordinates := by
  exact Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure (ℝ × ℝ))) nilAngleCoordinates

private theorem measurePreserving_insertNilRoot {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SigmaFinite μ] :
    MeasurePreserving insertNilRoot μ ((WP.V5.BC.angleVolume (.nil : Shape)).prod μ) := by
  refine ⟨insertNilRoot.measurable,?_⟩
  rw [angleVolume_nil, Measure.dirac_prod]
  rfl

/-- Coordinate-equivalence of all literal grafted angle cells, with all root
angles separated from the independent coordinate family at the original ports. -/
def splitGraftedLeaves : (s : Shape) → (t : LeafNodeIndex s → Shape) →
    Coordinates (graftLeafShapes s t) ≃ᵐ Coordinates s × (∀ i : LeafNodeIndex s, Coordinates (t i))
  | .nil, t =>
      (MeasurableEquiv.piUnique (π := fun i : Unit => Coordinates (t i))).symm.trans insertNilRoot
  | .node () l r, t =>
      let tl : LeafNodeIndex l → Shape := fun i => t (Sum.inl i)
      let tr : LeafNodeIndex r → Shape := fun i => t (Sum.inr i)
      (WP.V5.BC.splitBranch (graftLeafShapes l tl) (graftLeafShapes r tr)).trans
        (((MeasurableEquiv.refl (ℝ × ℝ)).prodCongr
          ((splitGraftedLeaves l tl).prodCongr (splitGraftedLeaves r tr))).trans
            (separateGraftCoordinates.trans
              ((WP.V5.BC.splitBranch l r).symm.prodCongr
                (MeasurableEquiv.sumPiEquivProdPi
                  (fun i : LeafNodeIndex l ⊕ LeafNodeIndex r => Coordinates (t i))).symm)))

/-- The old underlying Lebesgue angle measure factors exactly into the
whole original patch and the independent complete coordinate arrays of all
its actual descendants. This is before imposing the cut inequalities. -/
theorem measurePreserving_splitGraftedLeaves (s : Shape) (t : LeafNodeIndex s → Shape) :
    MeasurePreserving (splitGraftedLeaves s t) (WP.V5.BC.angleVolume (graftLeafShapes s t))
      ((WP.V5.BC.angleVolume s).prod (Measure.pi (fun i => WP.V5.BC.angleVolume (t i)))) := by
  induction s with
  | nil =>
    exact (measurePreserving_insertNilRoot _).comp
      ((measurePreserving_piUnique (fun i : Unit => WP.V5.BC.angleVolume (t i))).symm
        (MeasurableEquiv.piUnique (π := fun i : Unit => Coordinates (t i))))
  | node u l r hl hr =>
    cases u
    let tl : LeafNodeIndex l → Shape := fun i => t (Sum.inl i)
    let tr : LeafNodeIndex r → Shape := fun i => t (Sum.inr i)
    have hSplit := WP.V5.BC.measurePreserving_splitBranch (graftLeafShapes l tl) (graftLeafShapes r tr)
    have hChildren := (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).prod ((hl tl).prod (hr tr))
    have hMiddle := measurePreserving_separateGraftCoordinates (volume : Measure (ℝ × ℝ))
      (WP.V5.BC.angleVolume l) (Measure.pi (fun i => WP.V5.BC.angleVolume (tl i)))
      (WP.V5.BC.angleVolume r) (Measure.pi (fun i => WP.V5.BC.angleVolume (tr i)))
    have hPatch := (WP.V5.BC.measurePreserving_splitBranch l r).symm (WP.V5.BC.splitBranch l r)
    have hForest := measurePreserving_sumPiEquivProdPi_symm
      (fun i : LeafNodeIndex l ⊕ LeafNodeIndex r => WP.V5.BC.angleVolume (t i))
    exact (hPatch.prod hForest).comp (hMiddle.comp (hChildren.comp hSplit))


/-- The true incoming angle of an attached tree, read at the same original
leaf in the retained angle skeleton. -/
def graftLeafIncoming : (θ : ℝ) → (s : Shape) → Coordinates s → LeafNodeIndex s → ℝ
  | θ, .nil, _, _ => θ
  | _, .node () l r, x, .inl i =>
      graftLeafIncoming (firstAngles l r x).1 l (leftCoordinates l r x) i
  | _, .node () l r, x, .inr i =>
      graftLeafIncoming (firstAngles l r x).2 r (rightCoordinates l r x) i

private theorem graftLeafIncoming_packed (l r : Shape) (ab : ℝ × ℝ) (x : Coordinates l)
    (y : Coordinates r) (θ : ℝ) :
    let u := (WP.V5.BC.splitBranch l r).symm (ab,x,y)
    (∀ i : LeafNodeIndex l,
      graftLeafIncoming θ (.node () l r) u (Sum.inl i) = graftLeafIncoming ab.1 l x i) ∧
    (∀ i : LeafNodeIndex r,
      graftLeafIncoming θ (.node () l r) u (Sum.inr i) = graftLeafIncoming ab.2 r y i) := by
  dsimp only
  constructor
  · intro i
    simp only [graftLeafIncoming,CyclicReroot.packed_first,CyclicReroot.packed_left]
  · intro i
    simp only [graftLeafIncoming,CyclicReroot.packed_first,CyclicReroot.packed_right]

/-- On the actual retained crop every black child is attached at a
parent type at most pi/2. This is the actual cut test on that edge. -/
theorem graftLeafIncoming_crop_black_le_half (θ : ℝ) (t : AngleTree)
    (i : LeafNodeIndex (skeletonCell (crop t)).1) (hi : ¬ redLeafAt (crop t) i) :
    graftLeafIncoming θ (skeletonCell (crop t)).1 (skeletonCell (crop t)).2 i ≤ Real.pi/2 := by
  classical
  let P (a : ℝ) (c : CroppedTree) := ∀ j : LeafNodeIndex (skeletonCell c).1, ¬ redLeafAt c j →
    graftLeafIncoming a (skeletonCell c).1 (skeletonCell c).2 j ≤ Real.pi/2
  have hCut (a : ℝ) (t : AngleTree) (ht : P a (crop t)) :
      P a (if cutAt a t then .blackLeaf t else crop t) := by
    by_cases h : cutAt a t
    · rw [ite_eq_left h]
      intro j _
      change a ≤ Real.pi/2
      exact h.1
    · rw [ite_eq_right h]
      exact ht
  induction t generalizing θ with
  | nil => exact (hi trivial).elim
  | node ab l r hl hr =>
    let L := if cutAt ab.1 l then CroppedTree.blackLeaf l else crop l
    let R := if cutAt ab.2 r then CroppedTree.blackLeaf r else crop r
    let p := skeletonCell L
    let q := skeletonCell R
    have hLeft : P ab.1 L := hCut ab.1 l (hl ab.1)
    have hRight : P ab.2 R := hCut ab.2 r (hr ab.2)
    let root := (WP.V5.BC.splitBranch p.1 q.1).symm (ab,p.2,q.2)
    change ¬ redLeafAt (.cubic ab L R) i at hi
    change graftLeafIncoming θ (.node () p.1 q.1) root i ≤ Real.pi/2
    have hIn := graftLeafIncoming_packed p.1 q.1 ab p.2 q.2 θ
    cases i with
    | inl j =>
      rw [hIn.1 j]
      exact hLeft j hi
    | inr j =>
      rw [hIn.2 j]
      exact hRight j hi

/-- Every actual leaf attachment angle of a strict patch is in the original
half-open valid type range. The types themselves are not reparametrized. -/
theorem graftLeafIncoming_bounds_of_strict (θ : ℝ) (s : Shape) (x : Coordinates s)
    (hx : StrictAdmissible θ s x) (i : LeafNodeIndex s) :
    graftLeafIncoming θ s x i ∈ Set.Ico (0 : ℝ) Real.pi := by
  induction s generalizing θ with
  | nil => cases i; exact hx
  | node u l r hl hr =>
    cases u
    cases i with
    | inl j => exact hl (firstAngles l r x).1 (leftCoordinates l r x) hx.2.2.2.2.2.2.1 j
    | inr j => exact hr (firstAngles l r x).2 (rightCoordinates l r x) hx.2.2.2.2.2.2.2 j

/-- The original angular domain of an actual grafted tree is precisely the
patch domain and all original child domains at their own incoming angles. -/
theorem admissible_splitGraftedLeaves (θ : ℝ) (s : Shape) (t : LeafNodeIndex s → Shape)
    (x : Coordinates (graftLeafShapes s t)) :
    let q := splitGraftedLeaves s t x
    WP.V5.BC.Admissible θ (graftLeafShapes s t) x ↔
      WP.V5.BC.Admissible θ s q.1 ∧
      ∀ i, WP.V5.BC.Admissible (graftLeafIncoming θ s q.1 i) (t i) (q.2 i) := by
  induction s generalizing θ with
  | nil =>
    change WP.V5.BC.Admissible θ (t ()) x ↔
      (0 ≤ θ ∧ θ < Real.pi) ∧ ∀ i : Unit, WP.V5.BC.Admissible θ (t i)
        ((MeasurableEquiv.piUnique (π := fun j : Unit => Coordinates (t j))).symm x i)
    constructor
    · intro hx
      refine ⟨WP.V5.BC.admissible_type_bounds _ _ _ hx, ?_⟩
      intro i
      cases i
      exact hx
    · intro hx
      exact hx.2 ()
  | node u l r hl hr =>
    cases u
    let tl : LeafNodeIndex l → Shape := fun i => t (Sum.inl i)
    let tr : LeafNodeIndex r → Shape := fun i => t (Sum.inr i)
    let a := graftLeafShapes l tl
    let b := graftLeafShapes r tr
    let p := WP.V5.BC.splitBranch a b x
    let sl := splitGraftedLeaves l tl p.2.1
    let sr := splitGraftedLeaves r tr p.2.2
    let root := (WP.V5.BC.splitBranch l r).symm (p.1,sl.1,sr.1)
    let children (i : LeafNodeIndex (.node () l r)) : Coordinates (t i) := match i with
      | .inl j => sl.2 j
      | .inr j => sr.2 j
    have hSplit : splitGraftedLeaves (.node () l r) t x = (root,children) := by
      apply Prod.ext
      · rfl
      · funext i
        cases i <;> rfl
    dsimp only
    rw [hSplit]
    change WP.V5.BC.Admissible θ (.node () a b) x ↔
      WP.V5.BC.Admissible θ (.node () l r) root ∧
      ∀ i, WP.V5.BC.Admissible (graftLeafIncoming θ (.node () l r) root i) (t i) (children i)
    rw [WP.V5.BC.admissible_branch_iff θ a b x,WP.V5.BC.admissible_branch_iff θ l r root]
    change (p ∈ WP.V5.BC.branchDomain θ a b) ↔
      (WP.V5.BC.splitBranch l r root ∈ WP.V5.BC.branchDomain θ l r) ∧ _
    rw [show WP.V5.BC.splitBranch l r root = (p.1,sl.1,sr.1) from
      (WP.V5.BC.splitBranch l r).apply_symm_apply _]
    simp only [WP.V5.BC.branchDomain,mem_ofPred_eq]
    have hL := hl p.1.1 tl p.2.1
    have hR := hr p.1.2 tr p.2.2
    dsimp only at hL hR
    rw [hL,hR]
    have hInput := graftLeafIncoming_packed l r p.1 sl.1 sr.1 θ
    constructor
    · rintro ⟨h0,hπ,hlo,hhi,⟨hL,hLS⟩,⟨hR,hRS⟩⟩
      refine ⟨⟨h0,hπ,hlo,hhi,hL,hR⟩,?_⟩
      rintro (i|i)
      · rw [hInput.1 i]
        exact hLS i
      · rw [hInput.2 i]
        exact hRS i
    · rintro ⟨⟨h0,hπ,hlo,hhi,hL,hR⟩,hSides⟩
      refine ⟨h0,hπ,hlo,hhi,⟨hL,?_⟩,⟨hR,?_⟩⟩
      · intro i
        have hi := hSides (Sum.inl i)
        rw [show graftLeafIncoming θ (.node () l r) root (Sum.inl i) =
          graftLeafIncoming p.1.1 l sl.1 i from hInput.1 i] at hi
        exact hi
      · intro i
        have hi := hSides (Sum.inr i)
        rw [show graftLeafIncoming θ (.node () l r) root (Sum.inr i) =
          graftLeafIncoming p.1.2 r sr.1 i from hInput.2 i] at hi
        exact hi


/-- Strict full-tree admissibility preserves the original incoming angle
and strict conditions of every attached finite branch. -/
theorem strictAdmissible_grafted_children (θ : ℝ) (s : Shape) (t : LeafNodeIndex s → Shape)
    (x : Coordinates (graftLeafShapes s t))
    (hx : StrictAdmissible θ (graftLeafShapes s t) x) :
    let q := splitGraftedLeaves s t x
    ∀ i, StrictAdmissible (graftLeafIncoming θ s q.1 i) (t i) (q.2 i) := by
  induction s generalizing θ with
  | nil =>
    intro q i
    cases i
    exact hx
  | node u l r hl hr =>
    cases u
    let tl : LeafNodeIndex l → Shape := fun i => t (Sum.inl i)
    let tr : LeafNodeIndex r → Shape := fun i => t (Sum.inr i)
    let a := graftLeafShapes l tl
    let b := graftLeafShapes r tr
    let p := WP.V5.BC.splitBranch a b x
    let sl := splitGraftedLeaves l tl p.2.1
    let sr := splitGraftedLeaves r tr p.2.2
    let root := (WP.V5.BC.splitBranch l r).symm (p.1,sl.1,sr.1)
    have hL : StrictAdmissible p.1.1 a p.2.1 := hx.2.2.2.2.2.2.1
    have hR : StrictAdmissible p.1.2 b p.2.2 := hx.2.2.2.2.2.2.2
    have hInput := graftLeafIncoming_packed l r p.1 sl.1 sr.1 θ
    intro q i
    cases i with
    | inl j =>
      change StrictAdmissible (graftLeafIncoming θ (.node () l r) root (Sum.inl j)) (tl j) (sl.2 j)
      rw [hInput.1 j]
      exact hl p.1.1 tl p.2.1 hL j
    | inr j =>
      change StrictAdmissible (graftLeafIncoming θ (.node () l r) root (Sum.inr j)) (tr j) (sr.2 j)
      rw [hInput.2 j]
      exact hr p.1.2 tr p.2.2 hR j

/-- The same actual conditional angular volume after separating all finite
branches, with no loss of the dependence of each incoming angle on the patch. -/
theorem map_cellMeasure_splitGraftedLeaves (θ : ℝ) (s : Shape)
    (t : LeafNodeIndex s → Shape) :
    (WP.V5.BC.cellMeasure θ (graftLeafShapes s t)).map (splitGraftedLeaves s t) =
      ((WP.V5.BC.angleVolume s).prod (Measure.pi (fun i => WP.V5.BC.angleVolume (t i)))).restrict
        {q | WP.V5.BC.Admissible θ s q.1 ∧
          ∀ i, WP.V5.BC.Admissible (graftLeafIncoming θ s q.1 i) (t i) (q.2 i)} := by
  let B : Set (Coordinates s × (∀ i : LeafNodeIndex s, Coordinates (t i))) :=
    {q | WP.V5.BC.Admissible θ s q.1 ∧
      ∀ i, WP.V5.BC.Admissible (graftLeafIncoming θ s q.1 i) (t i) (q.2 i)}
  let e := splitGraftedLeaves s t
  have hPre : e ⁻¹' B = {x | WP.V5.BC.Admissible θ (graftLeafShapes s t) x} := by
    ext x
    exact (admissible_splitGraftedLeaves θ s t x).symm
  have hMeasure := (measurePreserving_splitGraftedLeaves s t).map_eq
  change ((WP.V5.BC.angleVolume _).restrict {x | WP.V5.BC.Admissible θ _ x}).map e =
    ((WP.V5.BC.angleVolume s).prod (Measure.pi (fun i => WP.V5.BC.angleVolume (t i)))).restrict B
  rw [← hPre,← hMeasure,e.restrict_map]

end WP.V5.Brownian.BC.OrdinaryOffspring
