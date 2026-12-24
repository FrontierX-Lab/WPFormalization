import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftWeights

/-! Group the native finite side shapes for each exact marked patch. The
normalization uses the original critical half-type tree law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot hiding halfType
open Common ComponentPruning FirstRecordExact FixedCutProduct
open WP.V5.Brownian.BC.Geometry

/-- The true ordinary marked angular skeleton, before choosing the
independent complete finite side-tree shapes. -/
structure OrdinaryBlackGraftRoot where
  skeleton : Shape
  red : Option (LeafNodeIndex skeleton)
  mark : LeafNodeIndex skeleton
  markBlack : red ≠ some mark
  nontrivial : skeleton ≠ .nil

abbrev OrdinaryBlackGraftRoot.SideLeaf (r : OrdinaryBlackGraftRoot) :=
  GraftOtherBlackLeaf r.skeleton r.red r.mark

local instance graftRootSideLeafFintype (r : OrdinaryBlackGraftRoot) :
    Fintype r.SideLeaf := Fintype.ofFinite _

private def graftSideShapeArray (r : OrdinaryBlackGraftRoot) (side : r.SideLeaf → Shape)
    (j : LeafNodeIndex r.skeleton) : Shape := by
  classical
  exact if h : r.red ≠ some j ∧ j ≠ r.mark then side ⟨j,h⟩ else .nil

private theorem graftSideShapeArray_at (r : OrdinaryBlackGraftRoot) (side : r.SideLeaf → Shape)
    (j : r.SideLeaf) : graftSideShapeArray r side j.val = side j := by
  classical
  unfold graftSideShapeArray
  rw [dite_eq_left j.property]

private def fullGraftOfOrdinarySideShapes
    (q : Σ r : OrdinaryBlackGraftRoot, r.SideLeaf → Shape) : OrdinaryBlackGraftShape := by
  classical
  let r := q.1
  refine ⟨r.skeleton,r.red,graftSideShapeArray r q.2,r.mark,r.markBlack,?_,?_,r.nontrivial⟩
  · unfold graftSideShapeArray
    rw [dite_eq_right (fun h => h.2 rfl)]
  · intro j hj
    unfold graftSideShapeArray
    rw [dite_eq_right (fun h => h.1 hj)]

/-- Original shapes are grouped exactly by marked root and independent
shape choices at each other original black leaf. -/
def ordinaryBlackGraftShape_sideEquiv :
    OrdinaryBlackGraftShape ≃ (Σ r : OrdinaryBlackGraftRoot, r.SideLeaf → Shape) where
  toFun a := ⟨⟨a.skeleton,a.red,a.mark,a.markBlack,a.nontrivial⟩,fun j => a.children j.val⟩
  invFun := fullGraftOfOrdinarySideShapes
  left_inv a := by
    rcases a with ⟨s,red,children,mark,hi,hNil,hRed,hRoot⟩
    let r : OrdinaryBlackGraftRoot := ⟨s,red,mark,hi,hRoot⟩
    let side : r.SideLeaf → Shape := fun j => children j.val
    have he : graftSideShapeArray r side = children := by
      funext j
      by_cases hj : red ≠ some j ∧ j ≠ mark
      · exact graftSideShapeArray_at r side ⟨j,hj⟩
      · have hNil' : children j = .nil := by
          by_cases hm : j = mark
          · rwa [hm]
          · exact hRed j (Classical.byContradiction (fun hr => hj ⟨hr,hm⟩))
        unfold graftSideShapeArray
        rw [dite_eq_right hj,hNil']
    have same_shape (u v : LeafNodeIndex s → Shape) (huv : u = v)
        (hu : u mark = .nil) (hv : v mark = .nil)
        (hru : ∀ j, red = some j → u j = .nil) (hrv : ∀ j, red = some j → v j = .nil) :
        (⟨s,red,u,mark,hi,hu,hru,hRoot⟩ : OrdinaryBlackGraftShape) =
          ⟨s,red,v,mark,hi,hv,hrv,hRoot⟩ := by
      subst v
      rfl
    exact same_shape _ _ he _ _ _ _
  right_inv q := by
    rcases q with ⟨r,side⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext j
    exact graftSideShapeArray_at r side j

private theorem tsum_product_fin {T : Type*} :
    ∀ (n : ℕ) (w : Fin n → T → ℝ≥0∞),
      (∑' a : Fin n → T, ∏ i, w i (a i)) = ∏ i, ∑' t, w i t := by
  intro n
  induction n with
  | zero =>
    intro w
    let emptyShapeFamily : Unique (Fin 0 → T) := ⟨⟨fun i => Fin.elim0 i⟩,
      fun a => funext fun i => Fin.elim0 i⟩
    simp
  | succ n ih =>
    intro w
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => T)
    have hRight : (∏ i, ∑' t, w i t) =
        (∑' t, w 0 t) * ∏ i : Fin n, ∑' t, w i.succ t :=
      Fin.prod_univ_succ _
    rw [← e.tsum_eq, ENNReal.tsum_prod', hRight]
    have he (a : T × (Fin n → T)) :
        (∏ i, w i (e a i)) = w 0 a.1 * ∏ i : Fin n, w i.succ (a.2 i) := by
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [he, ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ih]

theorem tsum_product_finite {ι T : Type*} [Fintype ι]
    (w : ι → T → ℝ≥0∞) :
    (∑' a : ι → T, ∏ i, w i (a i)) = ∏ i, ∑' t, w i t := by
  classical
  let e := Fintype.equivFin ι
  let f : (ι → T) ≃ (Fin (Fintype.card ι) → T) := Equiv.arrowCongr e (Equiv.refl T)
  have hRight : (∏ i, ∑' t, w i t) = ∏ j, ∑' t, w (e.symm j) t :=
    (e.symm.prod_comp (fun i => ∑' t, w i t)).symm
  rw [← f.symm.tsum_eq, hRight]
  have he (a : Fin (Fintype.card ι) → T) :
      (∏ i, w i (f.symm a i)) = ∏ j, w (e.symm j) (a j) := by
    rw [← e.symm.prod_comp]
    refine Finset.prod_congr rfl ?_
    intro j _
    change w (e.symm j) (a (e (e.symm j))) = _
    rw [e.apply_symm_apply]
  simp_rw [he]
  exact tsum_product_fin _ _

/-- The mass of one complete shape under the literal critical half-type
finite-tree probability measure. -/
def ordinaryHalfShapeMass (s : Shape) : ℝ≥0∞ :=
  (ENNReal.ofReal xiCrit ^ s.numLeaves / ENNReal.ofReal ordinaryQ) *
    cellMeasure (Real.pi/2) s univ

/-- Summing the normalized masses over all independent actual finite side
shapes gives one for every original marked root. -/
theorem ordinary_black_graft_side_shape_mass_total (r : OrdinaryBlackGraftRoot) :
    (∑' t : r.SideLeaf → Shape, ∏ j : r.SideLeaf, ordinaryHalfShapeMass (t j)) = 1 := by
  rw [tsum_product_finite (fun (_ : r.SideLeaf) s => ordinaryHalfShapeMass s)]
  have h : (∑' s : Shape, ordinaryHalfShapeMass s) = 1 := ordinary_critical_half_shape_mass_total
  simp [h]

private def ordinaryBlackShapeSeed (a : OrdinaryBlackGraftShape) (x : Coordinates a.skeleton) :
    BlackMutantRootSeed :=
  ⟨⟨a.skeleton,a.red.map Sum.inr⟩,x,blackPortAtLeaf a.skeleton a.red a.mark a.markBlack⟩

private theorem measurable_ordinaryBlackShapeSeed (a : OrdinaryBlackGraftShape) :
    Measurable (ordinaryBlackShapeSeed a) := by
  let p : PatchShape := ⟨a.skeleton,a.red.map Sum.inr⟩
  change Measurable (fun x => (⟨p,x,blackPortAtLeaf a.skeleton a.red a.mark a.markBlack⟩ :
    BlackMutantRootSeed))
  exact (WP.V5.BC.measurable_sigma_inclusion p).comp (measurable_id.prodMk measurable_const)

local instance graftShapeKernelOtherBlackLeafFintype (s : Shape) (red : Option (LeafNodeIndex s))
    (mark : LeafNodeIndex s) : Fintype (GraftOtherBlackLeaf s red mark) := Fintype.ofFinite _

/-- Forget only the side-tree payloads of the original joint law. Each
native root-shape term gets the exact original marked coefficient times
the normalized shape masses of its independent full branches. -/
theorem original_black_root_measure_eq_global_shape_masses :
    (cutRecordMeasure halfType).map blackMutantAtFirstCut =
      Measure.sum (fun a : OrdinaryBlackGraftShape =>
        (patchWeight ⟨a.skeleton,a.red.map Sum.inr⟩ *
          ∏ j : GraftOtherBlackLeaf a.skeleton a.red a.mark, ordinaryHalfShapeMass (a.children j)) •
          (patchCellMeasure ⟨a.skeleton,a.red.map Sum.inr⟩).map (ordinaryBlackShapeSeed a)) := by
  let F : CutRecord → BlackMutantRootSeed × (List Bool → Option AngleTree) :=
    fun q => (blackMutantAtFirstCut q,blackSiblingAtFirstCut q)
  have hF : Measurable F := measurable_blackMutantAtFirstCut.prodMk
    (Measurable.of_eval measurable_blackSiblingAtFirstCut)
  have hRoot :
      (cutRecordMeasure halfType).map blackMutantAtFirstCut =
        ((cutRecordMeasure halfType).map F).map Prod.fst :=
    (Measure.map_map measurable_fst hF).symm
  rw [hRoot,original_black_root_and_sides_eq_global_graft_shapes,Measure.map_sum measurable_fst.aemeasurable]
  apply congrArg Measure.sum
  funext a
  let p : PatchShape := ⟨a.skeleton,a.red.map Sum.inr⟩
  let ν := Measure.pi fun j => cellMeasure (Real.pi/2) (a.children j)
  let G (z : Coordinates a.skeleton × (∀ j, Coordinates (a.children j))) :=
    ordinaryBlackGraftReadout a.skeleton z.1 a.red a.mark a.markBlack
      (fun j => decode (a.children j) (z.2 j))
  let g := ordinaryBlackShapeSeed a
  let w := ENNReal.ofReal WP.V5.BC.criticalXi ^ (graftLeafPrefix a.skeleton a.children a.mark).sideLeaves
  let halfMarginalChildSigmaFinite (j : LeafNodeIndex a.skeleton) :
      SigmaFinite (cellMeasure (Real.pi/2) (a.children j)) := by
    have he : cellMeasure (Real.pi/2) (a.children j) = (WP.V5.BC.angleVolume (a.children j)).restrict
        {z | StrictAdmissible (Real.pi/2) (a.children j) z} :=
      Common.Followup.cellMeasure_eq_strict _ _
    rw [he]
    infer_instance
  change (w • (((patchCellMeasure p).prod ν).map G)).map Prod.fst = _
  rw [Measure.map_smul _ measurable_fst.aemeasurable, AEMeasurable.map_map_of_aemeasurable
    measurable_fst.aemeasurable (aemeasurable_ordinaryBlackGraftReadout a)]
  have he : Prod.fst ∘ G = g ∘ Prod.fst := rfl
  have hg : Measurable g := measurable_ordinaryBlackShapeSeed a
  rw [he,← Measure.map_map hg measurable_fst,Measure.map_fst_prod,
    Measure.map_smul _ hg.aemeasurable,smul_smul]
  have hMass : ν univ = ∏ j, cellMeasure (Real.pi/2) (a.children j) univ :=
    Measure.pi_univ (fun j => cellMeasure (Real.pi/2) (a.children j))
  rw [hMass,ordinary_black_graft_total_side_weight]
  rfl

private def ordinaryGraftRootShape (r : OrdinaryBlackGraftRoot) : PatchShape :=
  ⟨r.skeleton,r.red.map Sum.inr⟩

private def ordinaryGraftRootSeed (r : OrdinaryBlackGraftRoot) (x : Coordinates r.skeleton) :
    BlackMutantRootSeed :=
  ⟨ordinaryGraftRootShape r,x,blackPortAtLeaf r.skeleton r.red r.mark r.markBlack⟩

/-- The original physical marked-root marginal equals the literal native
marked angular cell measure after summing all independently normalized
complete side-shape laws. -/
theorem original_black_root_measure_eq_native_marked_cells :
    (cutRecordMeasure halfType).map blackMutantAtFirstCut =
      Measure.sum (fun r : OrdinaryBlackGraftRoot =>
        patchWeight (ordinaryGraftRootShape r) •
          (patchCellMeasure (ordinaryGraftRootShape r)).map (ordinaryGraftRootSeed r)) := by
  rw [original_black_root_measure_eq_global_shape_masses]
  ext S hS
  simp only [Measure.sum_apply _ hS,Measure.smul_apply,smul_eq_mul]
  rw [← ordinaryBlackGraftShape_sideEquiv.symm.tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro r
  have hTerm (side : r.SideLeaf → Shape) :
      let a := ordinaryBlackGraftShape_sideEquiv.symm ⟨r,side⟩
      (patchWeight ⟨a.skeleton,a.red.map Sum.inr⟩ *
        ∏ j : GraftOtherBlackLeaf a.skeleton a.red a.mark, ordinaryHalfShapeMass (a.children j)) *
          ((patchCellMeasure ⟨a.skeleton,a.red.map Sum.inr⟩).map (ordinaryBlackShapeSeed a)) S =
        (∏ j : r.SideLeaf, ordinaryHalfShapeMass (side j)) *
          (patchWeight (ordinaryGraftRootShape r) *
            ((patchCellMeasure (ordinaryGraftRootShape r)).map (ordinaryGraftRootSeed r)) S) := by
    dsimp only
    change (patchWeight (ordinaryGraftRootShape r) *
        ∏ j : r.SideLeaf, ordinaryHalfShapeMass (graftSideShapeArray r side j.val)) *
          ((patchCellMeasure (ordinaryGraftRootShape r)).map (ordinaryGraftRootSeed r)) S = _
    simp_rw [graftSideShapeArray_at]
    ac_rfl
  simp_rw [hTerm]
  rw [ENNReal.tsum_mul_right,ordinary_black_graft_side_shape_mass_total,one_mul]

private abbrev AllOrdinaryMarkedPatch := Σ p : PatchShape, BlackOffspringPort p

private abbrev NonemptyOrdinaryMarkedPatch :=
  {m : AllOrdinaryMarkedPatch // ¬ RootPortRed m.1 ∧ m.1.shape ≠ .nil}

private theorem map_downward_red_injective (s : Shape) :
    Function.Injective (fun red : Option (LeafNodeIndex s) => red.map (Sum.inr : _ → LeafIndex s)) := by
  intro a b h
  cases a <;> cases b <;> simp_all

private def ordinaryGraftRootMarkedPatch (r : OrdinaryBlackGraftRoot) : NonemptyOrdinaryMarkedPatch := by
  refine ⟨⟨ordinaryGraftRootShape r,blackPortAtLeaf r.skeleton r.red r.mark r.markBlack⟩,?_,r.nontrivial⟩
  rcases r with ⟨s,red,mark,hi,hn⟩
  cases red <;> simp [ordinaryGraftRootShape,RootPortRed]

private def ordinaryGraftRootMarkedEquiv : OrdinaryBlackGraftRoot ≃ NonemptyOrdinaryMarkedPatch :=
  Equiv.ofBijective ordinaryGraftRootMarkedPatch (by
    constructor
    · rintro ⟨s,red,mark,hi,hn⟩ ⟨s',red',mark',hi',hn'⟩ h
      have hMarked := congrArg (fun q : NonemptyOrdinaryMarkedPatch => q.val) h
      have hs : s = s' := congrArg (fun p : AllOrdinaryMarkedPatch => p.1.shape) hMarked
      subst s'
      have hShapeData := congrArg patchShapeEquiv (congrArg Sigma.fst hMarked)
      change (⟨s,red.map Sum.inr⟩ : Σ u : Shape, Option (LeafIndex u)) = ⟨s,red'.map Sum.inr⟩ at hShapeData
      have hRed : red.map (Sum.inr : LeafNodeIndex s → LeafIndex s) = red'.map Sum.inr :=
        eq_of_heq (Sigma.mk.inj hShapeData).2
      have he : red = red' := map_downward_red_injective s hRed
      subst red'
      have hI : blackPortAtLeaf s red mark hi = blackPortAtLeaf s red mark' hi' :=
        eq_of_heq (Sigma.mk.inj hMarked).2
      have hm : mark = mark' := Sum.inr.inj
        (congrArg (fun p : BlackOffspringPort ⟨s,red.map Sum.inr⟩ => p.val.val) hI)
      subst mark'
      rfl
    · rintro ⟨⟨⟨s,redPort⟩,pmark⟩,hnr,hn⟩
      have hRed : ∃ red : Option (LeafNodeIndex s), redPort = red.map Sum.inr := by
        cases redPort with
        | none => exact ⟨none,rfl⟩
        | some j =>
          cases j with
          | inl j => cases j; exact (hnr rfl).elim
          | inr j => exact ⟨some j,rfl⟩
      obtain ⟨red,rfl⟩ := hRed
      rcases pmark with ⟨⟨mark,hColour⟩,hDown⟩
      cases mark with
      | inl j => cases j; exact (hDown rfl).elim
      | inr j =>
        have hi : red ≠ some j := fun h => hColour (by simp [h])
        exact ⟨⟨s,red,j,hi,hn⟩,rfl⟩)

private def markedPatchSeed (p : PatchShape) (i : BlackOffspringPort p)
    (x : Coordinates p.shape) : BlackMutantRootSeed := ⟨p,x,i⟩

private theorem measurable_markedPatchSeed (p : PatchShape) (i : BlackOffspringPort p) :
    Measurable (markedPatchSeed p i) := by
  change Measurable (fun x => (⟨p,x,i⟩ : BlackMutantRootSeed))
  exact (WP.V5.BC.measurable_sigma_inclusion p).comp (measurable_id.prodMk measurable_const)

private theorem countMarkedPatch_apply (p : PatchShape)
    (A : Set BlackMutantRootSeed) (hA : MeasurableSet A) :
    (((patchCellMeasure p).prod Measure.count).map (Sigma.mk p)) A =
      ∑' i : BlackOffspringPort p, ((patchCellMeasure p).map (markedPatchSeed p i)) A := by
  let patchSigmaFinite : SigmaFinite (patchCellMeasure p) := by
    change SigmaFinite ((WP.V5.BC.angleVolume p.shape).restrict {x | BlobPatchCell p x})
    infer_instance
  rw [Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion p) hA,
    Measure.prod_apply_symm ((WP.V5.BC.measurable_sigma_inclusion p) hA),lintegral_count]
  apply tsum_congr
  intro i
  rw [Measure.map_apply (measurable_markedPatchSeed p i) hA]
  rfl

private theorem nilMarkedBlackPatch_zero (p : PatchShape) (hp : ¬ RootPortRed p)
    (hs : p.shape = .nil) (i : BlackOffspringPort p) : patchCellMeasure p = 0 := by
  rcases p with ⟨s,red⟩
  change s = .nil at hs
  subst s
  cases red with
  | none => exact patch_nil_no_red_zero
  | some red =>
    rcases red with u | u
    · cases u; exact (hp rfl).elim
    · cases u
      rcases i with ⟨⟨j,hColour⟩,hDown⟩
      rcases j with j | j
      · cases j; exact (hDown rfl).elim
      · cases j; exact (hColour rfl).elim

/-- The actual first black cut has the literal ordinary marked-root angular
law, with the physical black port and all original angular coordinates. -/
theorem blackMutantAtFirstCut_eq_blackMutantRootMeasure :
    (cutRecordMeasure halfType).map blackMutantAtFirstCut = blackMutantRootMeasure := by
  rw [original_black_root_measure_eq_native_marked_cells]
  symm
  ext A hA
  let G : Set AllOrdinaryMarkedPatch := {m | ¬ RootPortRed m.1 ∧ m.1.shape ≠ .nil}
  let f (m : AllOrdinaryMarkedPatch) :=
    patchWeight m.1 * (((patchCellMeasure m.1).map (markedPatchSeed m.1 m.2)) A)
  calc
    blackMutantRootMeasure A = ∑' m : AllOrdinaryMarkedPatch, G.indicator f m := by
      rw [blackMutantRootMeasure,Measure.sum_apply _ hA,ENNReal.tsum_sigma']
      apply tsum_congr
      intro p
      by_cases hp : RootPortRed p
      · rw [ite_eq_left hp,Measure.coe_zero,Pi.zero_apply]
        have hz (i : BlackOffspringPort p) : G.indicator f ⟨p,i⟩ = 0 := by
          have hBad : (⟨p,i⟩ : AllOrdinaryMarkedPatch) ∉ G := fun h => h.1 hp
          exact indicator_of_notMem hBad f
        simp only [hz,tsum_zero]
      · rw [ite_eq_right hp,Measure.smul_apply,smul_eq_mul,countMarkedPatch_apply p A hA,
          ← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro i
        by_cases hs : p.shape = .nil
        · rw [indicator_of_notMem (fun h : (⟨p,i⟩ : AllOrdinaryMarkedPatch) ∈ G => h.2 hs),
            nilMarkedBlackPatch_zero p hp hs i,Measure.map_zero,Measure.coe_zero,Pi.zero_apply,mul_zero]
        · exact (indicator_of_mem (show (⟨p,i⟩ : AllOrdinaryMarkedPatch) ∈ G from ⟨hp,hs⟩) f).symm
    _ = ∑' m : G, f m.val := (tsum_subtype G f).symm
    _ = ∑' r : OrdinaryBlackGraftRoot, f (ordinaryGraftRootMarkedEquiv r).val :=
      (ordinaryGraftRootMarkedEquiv.tsum_eq (fun m : G => f m.val)).symm
    _ = _ := by
      rw [Measure.sum_apply _ hA]
      simp only [Measure.smul_apply,smul_eq_mul]
      rfl

/-- Projecting the original marked black cut to its unmarked patch gives
the original offspring-size-biased angular law. -/
theorem original_black_root_unmarked_size_bias :
    (cutRecordMeasure halfType).map (forgetBlackMutant ∘ blackMutantAtFirstCut) =
      CutRootComparison.cutRootMeasure.withDensity (fun d => ((blackPorts d.1 - 1 : ℕ) : ℝ≥0∞)) := by
  rw [← Measure.map_map measurable_forgetBlackMutant measurable_blackMutantAtFirstCut,
    blackMutantAtFirstCut_eq_blackMutantRootMeasure,map_forgetBlackMutant]

open RootCone SourceTail

/-- The exact original marked root law is a probability measure. -/
theorem original_blackMutantRootMeasure_probability : IsProbabilityMeasure blackMutantRootMeasure := by
  let S : SourceFamily := fun θ => Classical.choice (classical_spine_source_exists θ)
  let cutProbability : IsProbabilityMeasure (cutRecordMeasure halfType) :=
    cutRecordMeasure_probability S halfType (S halfType)
  rw [← blackMutantAtFirstCut_eq_blackMutantRootMeasure]
  exact (Measure.isProbabilityMeasure_map_iff measurable_blackMutantAtFirstCut.aemeasurable).mpr cutProbability

/-- The original continuing infinite child is independent of the exact
size-biased original marked angular root. -/
theorem original_black_root_marked_successor (S : SourceFamily) (T : ClassicalSpineSource halfType) :
    (recordedCutLaw halfType T).map (Prod.map blackMutantAtFirstCut id) =
      blackMutantRootMeasure.prod (sourceTrajectoryLaw halfType (S halfType)) := by
  simpa only [blackMutantAtFirstCut_eq_blackMutantRootMeasure] using
    blackMutantAtFirstCut_whole_successor S T

/-- The exact coefficient of one complete original shape in the ordinary
critical half-type finite-tree distribution. -/
def ordinaryHalfShapeCoefficient (s : Shape) : ℝ≥0∞ :=
  ENNReal.ofReal xiCrit ^ s.numLeaves / ENNReal.ofReal ordinaryQ

/-- The fixed complete shape component of the same original critical
half-type finite-tree probability. -/
def ordinaryHalfShapeComponent (s : Shape) : Measure FiniteTree :=
  ordinaryHalfShapeCoefficient s • (cellMeasure (Real.pi/2) s).map (Sigma.mk s)

theorem ordinary_critical_half_eq_shape_sum :
    criticalTreeMeasure (Real.pi/2) = Measure.sum ordinaryHalfShapeComponent := by
  ext U hU
  rw [criticalTreeMeasure,Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ hU,
    Measure.sum_apply _ hU,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro s
  rw [ordinaryHalfShapeComponent,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    ordinaryHalfShapeCoefficient]
  change (ENNReal.ofReal ordinaryQ)⁻¹ * (_ * _) = _
  rw [div_eq_mul_inv (ENNReal.ofReal xiCrit ^ s.numLeaves) (ENNReal.ofReal ordinaryQ)]
  ac_rfl

/-- Each original critical shape component has finite mass. -/
theorem ordinaryHalfShapeComponent_finite (s : Shape) : IsFiniteMeasure (ordinaryHalfShapeComponent s) := by
  let halfShapeTotalProbability : IsProbabilityMeasure (criticalTreeMeasure (Real.pi/2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  apply isFiniteMeasure_of_le (criticalTreeMeasure (Real.pi/2))
  rw [ordinary_critical_half_eq_shape_sum]
  exact Measure.le_sum ordinaryHalfShapeComponent s

/-- The original joint distribution of finitely many independent critical
half-type trees is the sum over all of their actual complete shape arrays. -/
theorem ordinary_critical_half_forest_eq_shape_sum (I : Type*) [Fintype I] :
    Measure.pi (fun _ : I => criticalTreeMeasure (Real.pi/2)) =
      Measure.sum (fun shapes : I → Shape =>
        Measure.pi fun j => ordinaryHalfShapeComponent (shapes j)) := by
  let halfArrayProbability (j : I) : IsProbabilityMeasure (criticalTreeMeasure (Real.pi/2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let shapeArrayFinite (shapes : I → Shape) (j : I) :
      IsFiniteMeasure (ordinaryHalfShapeComponent (shapes j)) :=
    ordinaryHalfShapeComponent_finite _
  apply Measure.pi_eq
  intro S hS
  rw [Measure.sum_apply _ (MeasurableSet.univ_pi hS)]
  have hShape (a : I → Shape) :
      (Measure.pi fun j => ordinaryHalfShapeComponent (a j)) (univ.pi S) =
        ∏ j, ordinaryHalfShapeComponent (a j) (S j) :=
    Measure.pi_pi _ _
  have hTotal (j : I) :
      criticalTreeMeasure (Real.pi/2) (S j) = ∑' s : Shape, ordinaryHalfShapeComponent s (S j) := by
    rw [ordinary_critical_half_eq_shape_sum,Measure.sum_apply _ (hS j)]
  simp_rw [hShape,hTotal]
  exact tsum_product_finite (fun j s => ordinaryHalfShapeComponent s (S j))

end WP.V5.Brownian.BC.OrdinaryOffspring
