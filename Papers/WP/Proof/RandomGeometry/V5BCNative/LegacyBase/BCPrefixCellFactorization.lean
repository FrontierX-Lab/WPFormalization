import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCUniformMarkedTips
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.BC

abbrev Angle := ℝ × ℝ

instance angleVolume_sigmaFinite (s : Shape) : SigmaFinite (angleVolume s) := by
  change SigmaFinite (volume : Measure (Coordinates s))
  infer_instance

/-- The actual coordinate permutation separating the two child angle arrays. -/
def splitTail (l r : Shape) : (Fin (l.numNodes + r.numNodes) → Angle) ≃ᵐ
    Coordinates l × Coordinates r :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (l.numNodes + r.numNodes) ↦ Angle)
    finSumFinEquiv).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin l.numNodes ⊕ Fin r.numNodes ↦ Angle))

theorem measurePreserving_splitTail (l r : Shape) :
    MeasurePreserving (splitTail l r) volume volume := by
  exact (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Fin l.numNodes ⊕ Fin r.numNodes ↦ Angle)).comp
      (volume_measurePreserving_piCongrLeft
        (fun _ : Fin (l.numNodes + r.numNodes) ↦ Angle) finSumFinEquiv).symm

/-- Separate the root split from the full left/right cells, without dropping any angles. -/
def splitBranch (l r : Shape) : Coordinates (.node () l r) ≃ᵐ
    Angle × Coordinates l × Coordinates r :=
  (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (l.numNodes + r.numNodes + 1) ↦ Angle) 0).trans
      ((MeasurableEquiv.refl Angle).prodCongr (splitTail l r))

theorem splitBranch_apply (l r : Shape) (x : Coordinates (.node () l r)) :
    splitBranch l r x = (firstAngles l r x, leftCoordinates l r x, rightCoordinates l r x) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    apply congrArg x
    apply Fin.ext
    rfl
  · funext i
    apply congrArg x
    apply Fin.ext
    rfl

theorem measurePreserving_splitBranch (l r : Shape) :
    MeasurePreserving (splitBranch l r) (angleVolume (.node () l r))
      ((volume : Measure Angle).prod ((angleVolume l).prod (angleVolume r))) := by
  exact ((MeasurePreserving.id (volume : Measure Angle)).prod
    (measurePreserving_splitTail l r)).comp
      (volume_preserving_piFinSuccAbove
        (fun _ : Fin (l.numNodes + r.numNodes + 1) ↦ Angle) 0)

/-- The split cell's literal angle constraints. -/
def branchDomain (θ : ℝ) (l r : Shape) : Set (Angle × Coordinates l × Coordinates r) :=
  {q | 0 ≤ θ ∧ θ < Real.pi ∧ θ < q.1.1 + q.1.2 ∧ q.1.1 + q.1.2 < Real.pi ∧
    Admissible q.1.1 l q.2.1 ∧ Admissible q.1.2 r q.2.2}

theorem splitBranch_preimage_domain (θ : ℝ) (l r : Shape) :
    splitBranch l r ⁻¹' branchDomain θ l r = {x | Admissible θ (.node () l r) x} := by
  ext x
  rw [mem_preimage, splitBranch_apply]
  rfl

theorem measurableSet_branchDomain (θ : ℝ) (l r : Shape) :
    MeasurableSet (branchDomain θ l r) := by
  have hpre := measurableSet_admissible θ (.node () l r)
  rw [← splitBranch_preimage_domain] at hpre
  exact (splitBranch l r).measurableSet_preimage.mp hpre

/-- An actual change of variables for the BC Lebesgue cell, before introducing
Boltzmann normalization or any probabilistic prefix assertion. -/
theorem map_cellMeasure_splitBranch (θ : ℝ) (l r : Shape) :
    (cellMeasure θ (.node () l r)).map (splitBranch l r) =
      ((volume : Measure Angle).prod ((angleVolume l).prod (angleVolume r))).restrict
        (branchDomain θ l r) := by
  ext A hA
  rw [Measure.map_apply (splitBranch l r).measurable hA, cellMeasure,
    Measure.restrict_apply ((splitBranch l r).measurable hA), Measure.restrict_apply hA,
    ← (measurePreserving_splitBranch l r).map_eq,
    Measure.map_apply (splitBranch l r).measurable
      (hA.inter (measurableSet_branchDomain θ l r))]
  congr 1

/-- Coordinate reassociation which moves the omitted subtree behind the retained data. -/
def pullMiddle (A P T S : Type*) [MeasurableSpace A] [MeasurableSpace P]
    [MeasurableSpace T] [MeasurableSpace S] :
    A × ((P × T) × S) ≃ᵐ (A × (P × S)) × T :=
  ((MeasurableEquiv.refl A).prodCongr MeasurableEquiv.prodAssoc).trans
    (MeasurableEquiv.prodAssoc.symm.trans
    (((MeasurableEquiv.refl (A × P)).prodCongr MeasurableEquiv.prodComm).trans
    (MeasurableEquiv.prodAssoc.symm.trans
    (MeasurableEquiv.prodAssoc.prodCongr (MeasurableEquiv.refl T)))))

theorem measurePreserving_pullMiddle (A P T S : Type*) [MeasureSpace A] [MeasureSpace P]
    [MeasureSpace T] [MeasureSpace S] [SigmaFinite (volume : Measure A)]
    [SigmaFinite (volume : Measure P)] [SigmaFinite (volume : Measure T)]
    [SigmaFinite (volume : Measure S)] : MeasurePreserving (pullMiddle A P T S) := by
  exact (volume_preserving_prodAssoc.prod (MeasurePreserving.id (volume : Measure T))).comp
    (volume_preserving_prodAssoc.symm.comp
    (((MeasurePreserving.id (volume : Measure (A × P))).prod
      (Measure.measurePreserving_swap (μ := (volume : Measure T))
        (ν := (volume : Measure S)))).comp
    (volume_preserving_prodAssoc.symm.comp
    ((MeasurePreserving.id (volume : Measure A)).prod volume_preserving_prodAssoc))))

def pullLast (A S P T : Type*) [MeasurableSpace A] [MeasurableSpace S]
    [MeasurableSpace P] [MeasurableSpace T] :
    A × (S × (P × T)) ≃ᵐ (A × (S × P)) × T :=
  ((MeasurableEquiv.refl A).prodCongr MeasurableEquiv.prodAssoc.symm).trans
    MeasurableEquiv.prodAssoc.symm

theorem measurePreserving_pullLast (A S P T : Type*) [MeasureSpace A] [MeasureSpace S]
    [MeasureSpace P] [MeasureSpace T] [SigmaFinite (volume : Measure A)]
    [SigmaFinite (volume : Measure S)] [SigmaFinite (volume : Measure P)]
    [SigmaFinite (volume : Measure T)] : MeasurePreserving (pullLast A S P T) := by
  exact volume_preserving_prodAssoc.symm.comp
    ((MeasurePreserving.id (volume : Measure A)).prod volume_preserving_prodAssoc.symm)

def emptyCoordinates : Coordinates .nil := fun i ↦ Fin.elim0 i

instance emptyCoordinates_unique : Unique (Coordinates .nil) := by
  change Unique (Fin 0 → Angle)
  infer_instance

def splitHole (t : Shape) : Coordinates t ≃ᵐ Coordinates .nil × Coordinates t where
  toFun x := (emptyCoordinates, x)
  invFun x := x.2
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨a, b⟩
    exact Prod.ext (Subsingleton.elim _ _) rfl
  measurable_toFun := measurable_const.prodMk measurable_id
  measurable_invFun := measurable_snd

theorem measurePreserving_splitHole (t : Shape) :
    MeasurePreserving (splitHole t) (angleVolume t)
      ((angleVolume .nil).prod (angleVolume t)) := by
  refine ⟨(splitHole t).measurable, ?_⟩
  have hempty : angleVolume .nil = Measure.dirac emptyCoordinates := by
    change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure Angle)) = _
    exact Measure.pi_of_empty _ _
  rw [hempty, Measure.dirac_prod]
  rfl

/-- Every retained ancestor and entire sibling cell is separated from the terminal
cell by an actual measure-preserving coordinate permutation. -/
def splitContext : (c : PrefixContext Unit) → (t : Shape) →
    Coordinates (c.plug t) ≃ᵐ Coordinates (c.plug .nil) × Coordinates t
  | .hole, t => splitHole t
  | .left () s c, t =>
    (splitBranch (c.plug t) s).trans
    (((MeasurableEquiv.refl Angle).prodCongr
      ((splitContext c t).prodCongr (MeasurableEquiv.refl (Coordinates s)))).trans
    ((pullMiddle Angle (Coordinates (c.plug .nil)) (Coordinates t) (Coordinates s)).trans
      ((splitBranch (c.plug .nil) s).symm.prodCongr (MeasurableEquiv.refl (Coordinates t)))))
  | .right () s c, t =>
    (splitBranch s (c.plug t)).trans
    (((MeasurableEquiv.refl Angle).prodCongr
      ((MeasurableEquiv.refl (Coordinates s)).prodCongr (splitContext c t))).trans
    ((pullLast Angle (Coordinates s) (Coordinates (c.plug .nil)) (Coordinates t)).trans
      ((splitBranch s (c.plug .nil)).symm.prodCongr (MeasurableEquiv.refl (Coordinates t)))))

theorem measurePreserving_splitContext (c : PrefixContext Unit) (t : Shape) :
    MeasurePreserving (splitContext c t) (angleVolume (c.plug t))
      ((angleVolume (c.plug .nil)).prod (angleVolume t)) := by
  induction c with
  | hole => exact measurePreserving_splitHole t
  | left a s c hc =>
    cases a
    exact ((measurePreserving_splitBranch (c.plug .nil) s).symm.prod
      (MeasurePreserving.id (volume : Measure (Coordinates t)))).comp
      ((measurePreserving_pullMiddle Angle (Coordinates (c.plug .nil))
        (Coordinates t) (Coordinates s)).comp
      (((MeasurePreserving.id (volume : Measure Angle)).prod
        (hc.prod (MeasurePreserving.id (volume : Measure (Coordinates s))))).comp
        (measurePreserving_splitBranch (c.plug t) s)))
  | right a s c hc =>
    cases a
    exact ((measurePreserving_splitBranch s (c.plug .nil)).symm.prod
      (MeasurePreserving.id (volume : Measure (Coordinates t)))).comp
      ((measurePreserving_pullLast Angle (Coordinates s)
        (Coordinates (c.plug .nil)) (Coordinates t)).comp
      (((MeasurePreserving.id (volume : Measure Angle)).prod
        ((MeasurePreserving.id (volume : Measure (Coordinates s))).prod hc)).comp
        (measurePreserving_splitBranch s (c.plug t))))

def terminalType : ℝ → (c : PrefixContext Unit) → Coordinates (c.plug .nil) → ℝ
  | θ, .hole, _ => θ
  | _, .left () s c, x =>
    let q := splitBranch (c.plug .nil) s x
    terminalType q.1.1 c q.2.1
  | _, .right () s c, x =>
    let q := splitBranch s (c.plug .nil) x
    terminalType q.1.2 c q.2.2

@[fun_prop]
theorem measurable_terminalType_joint (c : PrefixContext Unit) :
    Measurable (fun p : ℝ × Coordinates (c.plug .nil) ↦ terminalType p.1 c p.2) := by
  induction c with
  | hole => exact measurable_fst
  | left a s c hc =>
    cases a
    have hq : Measurable (fun p : ℝ × Coordinates (.node () (c.plug .nil) s) ↦
        splitBranch (c.plug .nil) s p.2) :=
      (splitBranch (c.plug .nil) s).measurable.comp measurable_snd
    exact hc.comp (hq.fst.fst.prodMk hq.snd.fst)
  | right a s c hc =>
    cases a
    have hq : Measurable (fun p : ℝ × Coordinates (.node () s (c.plug .nil)) ↦
        splitBranch s (c.plug .nil) p.2) :=
      (splitBranch s (c.plug .nil)).measurable.comp measurable_snd
    exact hc.comp (hq.fst.snd.prodMk hq.snd.snd)

@[fun_prop]
theorem measurable_terminalType (θ : ℝ) (c : PrefixContext Unit) :
    Measurable (terminalType θ c) :=
  (measurable_terminalType_joint c).comp (measurable_const.prodMk measurable_id)

def decodeContext : (c : PrefixContext Unit) → Coordinates (c.plug .nil) → PrefixContext Angle
  | .hole, _ => .hole
  | .left () s c, x =>
    let q := splitBranch (c.plug .nil) s x
    .left q.1 (decode s q.2.2) (decodeContext c q.2.1)
  | .right () s c, x =>
    let q := splitBranch s (c.plug .nil) x
    .right q.1 (decode s q.2.1) (decodeContext c q.2.2)

theorem decodeContext_depth (c : PrefixContext Unit) (x : Coordinates (c.plug .nil)) :
    (decodeContext c x).depth = c.depth := by
  induction c with
  | hole => rfl
  | left a s c hc => cases a; simp only [decodeContext, PrefixContext.depth, hc]
  | right a s c hc => cases a; simp only [decodeContext, PrefixContext.depth, hc]

theorem decodeContext_sideLeaves (c : PrefixContext Unit) (x : Coordinates (c.plug .nil)) :
    (decodeContext c x).sideLeaves = c.sideLeaves := by
  induction c with
  | hole => rfl
  | left a s c hc =>
    cases a
    simp only [decodeContext, PrefixContext.sideLeaves, decode_numLeaves, hc]
  | right a s c hc =>
    cases a
    simp only [decodeContext, PrefixContext.sideLeaves, decode_numLeaves, hc]

theorem splitContext_left_apply (s : Shape) (c : PrefixContext Unit) (t : Shape)
    (x : Coordinates ((PrefixContext.left () s c).plug t)) :
    splitContext (.left () s c) t x =
      let q := splitBranch (c.plug t) s x
      let z := splitContext c t q.2.1
      ((splitBranch (c.plug .nil) s).symm (q.1, z.1, q.2.2), z.2) := rfl

theorem splitContext_right_apply (s : Shape) (c : PrefixContext Unit) (t : Shape)
    (x : Coordinates ((PrefixContext.right () s c).plug t)) :
    splitContext (.right () s c) t x =
      let q := splitBranch s (c.plug t) x
      let z := splitContext c t q.2.2
      ((splitBranch s (c.plug .nil)).symm (q.1, q.2.1, z.1), z.2) := rfl

theorem decode_branch (l r : Shape) (x : Coordinates (.node () l r)) :
    decode (.node () l r) x =
      .node (splitBranch l r x).1 (decode l (splitBranch l r x).2.1)
        (decode r (splitBranch l r x).2.2) := by
  rw [splitBranch_apply]
  rfl

/-- The coordinate factorization reconstructs the same real-angle tree and all
retained siblings. This is the bridge to the implemented uniform-tip prefix. -/
theorem decode_splitContext (c : PrefixContext Unit) (t : Shape)
    (x : Coordinates (c.plug t)) :
    decode (c.plug t) x =
      (decodeContext c (splitContext c t x).1).plug (decode t (splitContext c t x).2) := by
  induction c with
  | hole => rfl
  | left a s c hc =>
    cases a
    change Coordinates (.node () (c.plug t) s) at x
    let q := splitBranch (c.plug t) s x
    let z := splitContext c t q.2.1
    let p := (splitBranch (c.plug .nil) s).symm (q.1, z.1, q.2.2)
    change decode (.node () (c.plug t) s) x =
      (decodeContext (.left () s c) p).plug (decode t z.2)
    rw [decode_branch]
    simp only [p, decodeContext, MeasurableEquiv.apply_symm_apply, PrefixContext.plug]
    rw [hc]
  | right a s c hc =>
    cases a
    change Coordinates (.node () s (c.plug t)) at x
    let q := splitBranch s (c.plug t) x
    let z := splitContext c t q.2.2
    let p := (splitBranch s (c.plug .nil)).symm (q.1, q.2.1, z.1)
    change decode (.node () s (c.plug t)) x =
      (decodeContext (.right () s c) p).plug (decode t z.2)
    rw [decode_branch]
    simp only [p, decodeContext, MeasurableEquiv.apply_symm_apply, PrefixContext.plug]
    rw [hc]

theorem admissible_type_bounds (θ : ℝ) (s : Shape) (x : Coordinates s)
    (hx : Admissible θ s x) : 0 ≤ θ ∧ θ < Real.pi := by
  cases s with
  | nil => exact hx
  | node a l r => cases a; exact ⟨hx.1, hx.2.1⟩

theorem admissible_branch_iff (θ : ℝ) (l r : Shape) (x : Coordinates (.node () l r)) :
    Admissible θ (.node () l r) x ↔ splitBranch l r x ∈ branchDomain θ l r := by
  rw [splitBranch_apply]
  rfl

/-- The entire actual angle domain factors into retained-prefix constraints and
the ordinary terminal cell at the actually computed terminal type. -/
theorem admissible_splitContext (θ : ℝ) (c : PrefixContext Unit) (t : Shape)
    (x : Coordinates (c.plug t)) :
    Admissible θ (c.plug t) x ↔
      Admissible θ (c.plug .nil) (splitContext c t x).1 ∧
      Admissible (terminalType θ c (splitContext c t x).1) t (splitContext c t x).2 := by
  induction c generalizing θ with
  | hole =>
    change Admissible θ t x ↔ (0 ≤ θ ∧ θ < Real.pi) ∧ Admissible θ t x
    exact ⟨fun h ↦ ⟨admissible_type_bounds θ t x h, h⟩, And.right⟩
  | left a s c hc =>
    cases a
    change Coordinates (.node () (c.plug t) s) at x
    let q := splitBranch (c.plug t) s x
    let z := splitContext c t q.2.1
    let p := (splitBranch (c.plug .nil) s).symm (q.1, z.1, q.2.2)
    change Admissible θ (.node () (c.plug t) s) x ↔
      Admissible θ (.node () (c.plug .nil) s) p ∧
      Admissible (terminalType θ (.left () s c) p) t z.2
    rw [admissible_branch_iff, admissible_branch_iff]
    simp only [p, terminalType, MeasurableEquiv.apply_symm_apply]
    dsimp only [branchDomain, mem_ofPred_eq, q, z]
    rw [hc]
    tauto
  | right a s c hc =>
    cases a
    change Coordinates (.node () s (c.plug t)) at x
    let q := splitBranch s (c.plug t) x
    let z := splitContext c t q.2.2
    let p := (splitBranch s (c.plug .nil)).symm (q.1, q.2.1, z.1)
    change Admissible θ (.node () s (c.plug t)) x ↔
      Admissible θ (.node () s (c.plug .nil)) p ∧
      Admissible (terminalType θ (.right () s c) p) t z.2
    rw [admissible_branch_iff, admissible_branch_iff]
    simp only [p, terminalType, MeasurableEquiv.apply_symm_apply]
    dsimp only [branchDomain, mem_ofPred_eq, q, z]
    rw [hc]
    tauto

def prefixDomain (θ : ℝ) (c : PrefixContext Unit) (t : Shape) :
    Set (Coordinates (c.plug .nil) × Coordinates t) :=
  {q | Admissible θ (c.plug .nil) q.1 ∧ Admissible (terminalType θ c q.1) t q.2}

theorem splitContext_preimage_domain (θ : ℝ) (c : PrefixContext Unit) (t : Shape) :
    splitContext c t ⁻¹' prefixDomain θ c t = {x | Admissible θ (c.plug t) x} := by
  ext x
  exact (admissible_splitContext θ c t x).symm

theorem measurableSet_prefixDomain (θ : ℝ) (c : PrefixContext Unit) (t : Shape) :
    MeasurableSet (prefixDomain θ c t) := by
  have hpre := measurableSet_admissible θ (c.plug t)
  rw [← splitContext_preimage_domain] at hpre
  exact (splitContext c t).measurableSet_preimage.mp hpre

theorem map_cellMeasure_splitContext (θ : ℝ) (c : PrefixContext Unit) (t : Shape) :
    (cellMeasure θ (c.plug t)).map (splitContext c t) =
      ((angleVolume (c.plug .nil)).prod (angleVolume t)).restrict (prefixDomain θ c t) := by
  ext A hA
  rw [Measure.map_apply (splitContext c t).measurable hA, cellMeasure,
    Measure.restrict_apply ((splitContext c t).measurable hA), Measure.restrict_apply hA,
    ← (measurePreserving_splitContext c t).map_eq,
    Measure.map_apply (splitContext c t).measurable
      (hA.inter (measurableSet_prefixDomain θ c t)), Set.preimage_inter,
    splitContext_preimage_domain]

theorem map_fst_restrict_product {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SigmaFinite ν] (D : Set (A × B))
    (hD : MeasurableSet D) :
    ((μ.prod ν).restrict D).map Prod.fst =
      μ.withDensity (fun a ↦ ν (Prod.mk a ⁻¹' D)) := by
  ext S hS
  rw [Measure.map_apply measurable_fst hS, Measure.restrict_apply (measurable_fst hS),
    Measure.prod_apply ((measurable_fst hS).inter hD), withDensity_apply _ hS,
    ← lintegral_indicator hS]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha]
    congr 1
    ext b
    simp only [mem_preimage, mem_inter_iff, ha, true_and]
  · rw [Set.indicator_of_notMem ha]
    have hempty : Prod.mk a ⁻¹' (Prod.fst ⁻¹' S ∩ D) = ∅ := by
      ext b
      simp only [mem_preimage, mem_inter_iff, ha, false_and, mem_empty_iff_false]
    rw [hempty, measure_empty]

/-- The exact density obtained by integrating out the actual omitted subtree cell. -/
def prefixCellDensity (θ : ℝ) (c : PrefixContext Unit) (t : Shape)
    (p : Coordinates (c.plug .nil)) : ℝ≥0∞ :=
  angleVolume t (Prod.mk p ⁻¹' prefixDomain θ c t)

open Classical in
theorem prefixCellDensity_eq (θ : ℝ) (c : PrefixContext Unit) (t : Shape)
    (p : Coordinates (c.plug .nil)) :
    prefixCellDensity θ c t p =
      if Admissible θ (c.plug .nil) p then
        cellMeasure (terminalType θ c p) t univ else 0 := by
  classical
  by_cases hp : Admissible θ (c.plug .nil) p
  · rw [ite_eq_left hp, cellMeasure, Measure.restrict_apply_univ]
    change angleVolume t (Prod.mk p ⁻¹' prefixDomain θ c t) = _
    congr 1
    ext y
    simp only [mem_preimage, prefixDomain, mem_ofPred_eq, hp, true_and]
  · rw [ite_eq_right hp]
    change angleVolume t (Prod.mk p ⁻¹' prefixDomain θ c t) = 0
    have hempty : Prod.mk p ⁻¹' prefixDomain θ c t = ∅ := by
      ext y
      simp only [mem_preimage, prefixDomain, mem_ofPred_eq, hp, false_and, mem_empty_iff_false]
    rw [hempty, measure_empty]

/-- The genuine marginal RN formula for every fixed retained prefix and actual
terminal shape. It is proved by the cell change of variables and Tonelli. -/
theorem map_prefix_cellMeasure (θ : ℝ) (c : PrefixContext Unit) (t : Shape) :
    (cellMeasure θ (c.plug t)).map (fun x ↦ (splitContext c t x).1) =
      (angleVolume (c.plug .nil)).withDensity (prefixCellDensity θ c t) := by
  change (cellMeasure θ (c.plug t)).map (Prod.fst ∘ splitContext c t) = _
  rw [← Measure.map_map measurable_fst (splitContext c t).measurable,
    map_cellMeasure_splitContext]
  exact map_fst_restrict_product _ _ _ (measurableSet_prefixDomain θ c t)

/-- The count factor and the Lebesgue-cell projection refer to the same decoded
tree, with the same retained angles, siblings, depth and residual shape. -/
theorem actual_cell_mark_factor (c : PrefixContext Unit) (t : Shape)
    (x : Coordinates (c.plug t)) :
    let z := splitContext c t x
    let C := decodeContext c z.1
    let T := decode t z.2
    decode (c.plug t) x = C.plug T ∧
      (uniformTip (C.plug T)).toMeasure
        {i | ∃ j : Fin T.numLeaves, markedPrefix c.depth (C.plug T) i = some (C, ⟨T, j⟩)} =
        (t.numLeaves : ℝ≥0∞) / (c.plug t).numLeaves := by
  dsimp only
  refine ⟨decode_splitContext c t x, ?_⟩
  rw [← decodeContext_depth c (splitContext c t x).1, uniformTip_prefix_probability]
  simp only [PrefixContext.plug_numLeaves, decodeContext_sideLeaves, decode_numLeaves,
    Nat.add_sub_cancel_left]

end WP.V5.BC
