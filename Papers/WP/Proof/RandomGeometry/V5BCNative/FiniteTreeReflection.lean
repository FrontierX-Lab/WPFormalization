import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCPrefixCellFactorization
import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCSpinePrefixDensity
import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.ActualTreeProbabilities
import Papers.WP.Proof.RandomGeometry.V5BCNative.Common.AngleSpine
import Mathlib.Data.Fin.Rev

/-! Reflect the actual finite ordered angle trees at the incoming root.
The original full Lebesgue cells and uniform physical tip indices are
preserved. Reflection exchanges both children and their two angles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC

def reflectedShape : Shape → Shape
  | .nil => .nil
  | .node () l r => .node () (reflectedShape r) (reflectedShape l)

theorem reflectedShape_involutive : Function.Involutive reflectedShape := by
  intro s
  induction s with
  | nil => rfl
  | node a l r hl hr =>
    cases a
    simp only [reflectedShape,hl,hr]

@[simp] theorem reflectedShape_numLeaves (s : Shape) :
    (reflectedShape s).numLeaves = s.numLeaves := by
  induction s with
  | nil => rfl
  | node a l r hl hr =>
    cases a
    simp only [reflectedShape,BinaryTree.numLeaves,hl,hr,Nat.add_comm]

def reflectedShapeEquiv : Equiv.Perm Shape := reflectedShape_involutive.toPerm reflectedShape

def reflectedCoordinates : (s : Shape) → Coordinates s ≃ᵐ Coordinates (reflectedShape s)
  | .nil => MeasurableEquiv.refl _
  | .node () l r =>
    (WP.V5.BC.splitBranch l r).trans
      ((MeasurableEquiv.prodComm.prodCongr
        (((reflectedCoordinates l).prodCongr (reflectedCoordinates r)).trans
          MeasurableEquiv.prodComm)).trans
        (WP.V5.BC.splitBranch (reflectedShape r) (reflectedShape l)).symm)

theorem reflected_branch_coordinates (l r : Shape) (x : Coordinates (.node () l r)) :
    WP.V5.BC.splitBranch (reflectedShape r) (reflectedShape l)
      (reflectedCoordinates (.node () l r) x) =
      ((firstAngles l r x).swap, reflectedCoordinates r (rightCoordinates l r x),
        reflectedCoordinates l (leftCoordinates l r x)) := by
  change WP.V5.BC.splitBranch (reflectedShape r) (reflectedShape l)
    ((WP.V5.BC.splitBranch (reflectedShape r) (reflectedShape l)).symm
      (Prod.swap (WP.V5.BC.splitBranch l r x).1,
        reflectedCoordinates r (WP.V5.BC.splitBranch l r x).2.2,
        reflectedCoordinates l (WP.V5.BC.splitBranch l r x).2.1)) = _
  rw [MeasurableEquiv.apply_symm_apply,WP.V5.BC.splitBranch_apply]
  rfl

local instance reflectionAngleVolumeSigmaFinite (s : Shape) : SigmaFinite (angleVolume s) := by
  change SigmaFinite (volume : Measure (Coordinates s))
  infer_instance

theorem measurePreserving_reflectedCoordinates (s : Shape) :
    MeasurePreserving (reflectedCoordinates s) (angleVolume s) (angleVolume (reflectedShape s)) := by
  induction s with
  | nil => exact MeasurePreserving.id _
  | node a l r hl hr =>
    cases a
    let A := (volume : Measure (ℝ × ℝ))
    let L := angleVolume (reflectedShape l)
    let R := angleVolume (reflectedShape r)
    let : SigmaFinite L := reflectionAngleVolumeSigmaFinite (reflectedShape l)
    let : SigmaFinite R := reflectionAngleVolumeSigmaFinite (reflectedShape r)
    have hAngle : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) A A :=
      Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)
    have hChild : MeasurePreserving Prod.swap (L.prod R) (R.prod L) :=
      Measure.measurePreserving_swap
    exact ((WP.V5.BC.measurePreserving_splitBranch (reflectedShape r) (reflectedShape l)).symm
      (WP.V5.BC.splitBranch (reflectedShape r) (reflectedShape l))).comp
        ((hAngle.prod (hChild.comp (hl.prod hr))).comp (WP.V5.BC.measurePreserving_splitBranch l r))

theorem admissible_reflectedCoordinates (θ : ℝ) (s : Shape) (x : Coordinates s) :
    Admissible θ (reflectedShape s) (reflectedCoordinates s x) ↔ Admissible θ s x := by
  induction s generalizing θ with
  | nil => rfl
  | node a l r hl hr =>
    cases a
    let y : Coordinates (.node () (reflectedShape r) (reflectedShape l)) :=
      reflectedCoordinates (.node () l r) x
    change Admissible θ (.node () (reflectedShape r) (reflectedShape l)) y ↔
      Admissible θ (.node () l r) x
    have h := reflected_branch_coordinates l r x
    change WP.V5.BC.splitBranch (reflectedShape r) (reflectedShape l) y = _ at h
    rw [WP.V5.BC.splitBranch_apply] at h
    have hAngle : firstAngles (reflectedShape r) (reflectedShape l) y = (firstAngles l r x).swap :=
      congrArg Prod.fst h
    have hLeft : leftCoordinates (reflectedShape r) (reflectedShape l) y =
        reflectedCoordinates r (rightCoordinates l r x) := congrArg (fun v => v.2.1) h
    have hRight : rightCoordinates (reflectedShape r) (reflectedShape l) y =
        reflectedCoordinates l (leftCoordinates l r x) := congrArg (fun v => v.2.2) h
    simp only [Admissible,hAngle,hLeft,hRight,Prod.fst_swap,Prod.snd_swap,hr,hl]
    rw [add_comm (firstAngles l r x).2]
    tauto

theorem strictAdmissible_reflectedCoordinates (θ : ℝ) (s : Shape) (x : Coordinates s) :
    Common.StrictAdmissible θ (reflectedShape s) (reflectedCoordinates s x) ↔ Common.StrictAdmissible θ s x := by
  induction s generalizing θ with
  | nil => rfl
  | node a l r hl hr =>
    cases a
    let y : Coordinates (.node () (reflectedShape r) (reflectedShape l)) :=
      reflectedCoordinates (.node () l r) x
    change Common.StrictAdmissible θ (.node () (reflectedShape r) (reflectedShape l)) y ↔
      Common.StrictAdmissible θ (.node () l r) x
    have h := reflected_branch_coordinates l r x
    change WP.V5.BC.splitBranch (reflectedShape r) (reflectedShape l) y = _ at h
    rw [WP.V5.BC.splitBranch_apply] at h
    have hAngle : firstAngles (reflectedShape r) (reflectedShape l) y = (firstAngles l r x).swap :=
      congrArg Prod.fst h
    have hLeft : leftCoordinates (reflectedShape r) (reflectedShape l) y =
        reflectedCoordinates r (rightCoordinates l r x) := congrArg (fun v => v.2.1) h
    have hRight : rightCoordinates (reflectedShape r) (reflectedShape l) y =
        reflectedCoordinates l (leftCoordinates l r x) := congrArg (fun v => v.2.2) h
    simp only [Common.StrictAdmissible,hAngle,hLeft,hRight,Prod.fst_swap,Prod.snd_swap,hr,hl]
    rw [add_comm (firstAngles l r x).2]
    tauto

theorem measurePreserving_reflected_cell (θ : ℝ) (s : Shape) :
    MeasurePreserving (reflectedCoordinates s) (cellMeasure θ s) (cellMeasure θ (reflectedShape s)) := by
  let e := reflectedCoordinates s
  let B := {x | Admissible θ (reflectedShape s) x}
  have hB : e ⁻¹' B = {x | Admissible θ s x} := by
    ext x
    exact admissible_reflectedCoordinates θ s x
  refine ⟨e.measurable,?_⟩
  change ((angleVolume s).restrict {x | Admissible θ s x}).map e =
    (angleVolume (reflectedShape s)).restrict B
  rw [← hB,← e.restrict_map,(measurePreserving_reflectedCoordinates s).map_eq]

def reflectFiniteTree (t : FiniteTree) : FiniteTree :=
  ⟨reflectedShape t.1,reflectedCoordinates t.1 t.2⟩

theorem measurable_reflectFiniteTree : Measurable reflectFiniteTree := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  exact (WP.V5.BC.measurable_sigma_inclusion (reflectedShape s)).comp (reflectedCoordinates s).measurable

/-- The operation preserves the full finite Boltzmann slice at every
admissible incoming angle and fixed original number of leaves. -/
theorem reflectFiniteTree_fixedSize_preserving (θ : ℝ) (N : ℕ) :
    MeasurePreserving reflectFiniteTree (fixedSizeTreeMeasure θ N) (fixedSizeTreeMeasure θ N) := by
  refine ⟨measurable_reflectFiniteTree,?_⟩
  unfold fixedSizeTreeMeasure
  rw [Measure.map_smul _ measurable_reflectFiniteTree.aemeasurable,
    Measure.map_sum measurable_reflectFiniteTree.aemeasurable]
  congr 1
  let W := fun s : Shape =>
    if s.numLeaves = N then (cellMeasure θ s).map (Sigma.mk s) else 0
  rw [← Measure.sum_comp_equiv reflectedShapeEquiv W]
  apply congrArg Measure.sum
  funext s
  change (if s.numLeaves = N then (cellMeasure θ s).map (Sigma.mk s) else 0).map reflectFiniteTree =
    W (reflectedShape s)
  unfold W
  rw [reflectedShape_numLeaves]
  split_ifs with hs
  · rw [Measure.map_map measurable_reflectFiniteTree (WP.V5.BC.measurable_sigma_inclusion s)]
    have hEq : reflectFiniteTree ∘ Sigma.mk s = Sigma.mk (reflectedShape s) ∘ reflectedCoordinates s := rfl
    rw [hEq,← Measure.map_map (WP.V5.BC.measurable_sigma_inclusion (reflectedShape s))
      (reflectedCoordinates s).measurable,(measurePreserving_reflected_cell θ s).map_eq]
  · exact Measure.map_zero _


/-- The same reflection lies in the literal strict regular angle cell. -/
def reflectStrictFiniteTree (θ : ℝ) (t : Common.StrictFiniteTree θ) :
    Common.StrictFiniteTree θ :=
  ⟨reflectFiniteTree t.val, (strictAdmissible_reflectedCoordinates θ t.val.1 t.val.2).mpr t.property⟩

theorem measurable_reflectStrictFiniteTree (θ : ℝ) : Measurable (reflectStrictFiniteTree θ) :=
  (measurable_reflectFiniteTree.comp measurable_subtype_coe).subtype_mk

/-- The original left-to-right tip label reverses under reflection. -/
def reflectedTip (s : Shape) : Fin s.numLeaves ≃ Fin (reflectedShape s).numLeaves :=
  Fin.revPerm.trans (finCongr (reflectedShape_numLeaves s).symm)

@[simp] theorem reflectedTip_val (s : Shape) (i : Fin s.numLeaves) :
    (reflectedTip s i).val = s.numLeaves - (i.val + 1) := by
  rfl

private theorem measurePreserving_reflectedTip (s : Shape) :
    MeasurePreserving (reflectedTip s) (uniformTip s) (uniformTip (reflectedShape s)) := by
  have hm : Measurable (reflectedTip s) := measurable_of_finite _
  refine ⟨hm,?_⟩
  have hScalar : ((s.numLeaves : ℝ≥0∞)⁻¹) = ((reflectedShape s).numLeaves : ℝ≥0∞)⁻¹ := by
    rw [reflectedShape_numLeaves]
  rw [uniformTip,uniformTip,Measure.map_smul _ hm.aemeasurable,hScalar]
  congr 1
  ext U hU
  rw [Measure.map_apply hm hU,Measure.count_apply (hm hU),Measure.count_apply hU,
    ← (reflectedTip s).injective.encard_image,(reflectedTip s).image_preimage]

local instance reflectionCellSigmaFinite (θ : ℝ) (s : Shape) : SigmaFinite (cellMeasure θ s) := by
  change SigmaFinite ((angleVolume s).restrict _)
  infer_instance

local instance reflectionTipProbability (s : Shape) : IsProbabilityMeasure (uniformTip s) :=
  ⟨CriticalNormalization.actual_uniformTip_univ s⟩

/-- Reflect every original angle and the corresponding actual uniform tip. -/
def reflectMarkedFiniteTree (t : MarkedFiniteTree) : MarkedFiniteTree :=
  ⟨reflectedShape t.1,reflectedCoordinates t.1 t.2.1,reflectedTip t.1 t.2.2⟩

theorem measurable_reflectMarkedFiniteTree : Measurable reflectMarkedFiniteTree := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  refine (WP.V5.BC.measurable_sigma_inclusion (reflectedShape s)).comp ?_
  exact ((reflectedCoordinates s).measurable.comp measurable_fst).prodMk
    ((measurable_of_finite (reflectedTip s)).comp measurable_snd)

/-- The original fixed-size joint law of the full angle tree and uniform
tip is invariant under this exact marked reflection. -/
theorem reflectMarkedFiniteTree_fixedSize_preserving (θ : ℝ) (N : ℕ) :
    MeasurePreserving reflectMarkedFiniteTree (fixedSizeMarkedTreeMeasure θ N)
      (fixedSizeMarkedTreeMeasure θ N) := by
  refine ⟨measurable_reflectMarkedFiniteTree,?_⟩
  unfold fixedSizeMarkedTreeMeasure
  rw [Measure.map_smul _ measurable_reflectMarkedFiniteTree.aemeasurable,
    Measure.map_sum measurable_reflectMarkedFiniteTree.aemeasurable]
  congr 1
  let W : Shape → Measure MarkedFiniteTree := fun s =>
    if s.numLeaves = N then ((cellMeasure θ s).prod (uniformTip s)).map (Sigma.mk s) else 0
  rw [← Measure.sum_comp_equiv reflectedShapeEquiv W]
  apply congrArg Measure.sum
  funext s
  change (W s).map reflectMarkedFiniteTree = W (reflectedShape s)
  unfold W
  by_cases hs : s.numLeaves = N
  · have hs' : (reflectedShape s).numLeaves = N := (reflectedShape_numLeaves s).trans hs
    rw [ite_eq_left hs,ite_eq_left hs']
    let eTip : Fin s.numLeaves ≃ᵐ Fin (reflectedShape s).numLeaves :=
      ⟨reflectedTip s,measurable_of_finite _,measurable_of_finite _⟩
    let e := (reflectedCoordinates s).prodCongr eTip
    have he : reflectMarkedFiniteTree ∘ Sigma.mk s = Sigma.mk (reflectedShape s) ∘ e := rfl
    have hm : MeasurePreserving e ((cellMeasure θ s).prod (uniformTip s))
        ((cellMeasure θ (reflectedShape s)).prod (uniformTip (reflectedShape s))) :=
      (measurePreserving_reflected_cell θ s).prod (measurePreserving_reflectedTip s)
    rw [Measure.map_map measurable_reflectMarkedFiniteTree (WP.V5.BC.measurable_sigma_inclusion s),
      he,← Measure.map_map (WP.V5.BC.measurable_sigma_inclusion (reflectedShape s)) hm.measurable,
      hm.map_eq]
  · have hs' : (reflectedShape s).numLeaves ≠ N := fun h => hs ((reflectedShape_numLeaves s).symm.trans h)
    rw [ite_eq_right hs,ite_eq_right hs',Measure.map_zero]

end WP.V5.Brownian.BC
