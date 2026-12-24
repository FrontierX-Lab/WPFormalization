import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryAngularLocalCentering
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedWordLaw

/-! Exact independence of the whole original outgoing displacement vector
and the original complete children at any fixed ordinary offspring count. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot RedSlots CutRootComparison
open WP.V5.Brownian.BC.Geometry

attribute [local instance] ordinaryRootBlackSlotFintype

/-- The actual original displacement vector in ordinary black-child order. -/
def ordinaryRootDisplacementVector (k : ℕ) (r : OrdinaryRootForest) : Fin k → ℝ :=
  fun j => ordinaryAngularOutgoingLabel (j.val + 1) (ordinaryRootPatchReadout r)

/-- The actual complete ordinary children, reordered by the physical black slots. -/
def ordinaryOrderedFiniteChildren (k : ℕ) (r : OrdinaryRootForest) : Fin k → FiniteTree :=
  fun j => if h : (ordinaryRootBlackOrder r.1).length = k then
    r.2.2 (ordinaryRootBlackOrderEquiv r.1 (Fin.cast h.symm j))
    else ⟨.nil, WP.V5.BC.emptyCoordinates⟩

theorem measurable_ordinaryRootDisplacementVector (k : ℕ) :
    Measurable (ordinaryRootDisplacementVector k) :=
  Measurable.of_eval fun i =>
    (measurable_ordinaryAngularOutgoingLabel (i.val + 1)).comp measurable_ordinaryRootPatchReadout

theorem measurable_ordinaryOrderedFiniteChildren (k : ℕ) :
    Measurable (ordinaryOrderedFiniteChildren k) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  apply Measurable.of_eval
  intro j
  by_cases hp : (ordinaryRootBlackOrder p).length = k
  · let i := ordinaryRootBlackOrderEquiv p (Fin.cast hp.symm j)
    let F (x : Coordinates p.1 × (OrdinaryRootBlackSlot p.1 p.2 → FiniteTree)) := x.2 i
    have hm : Measurable F := (measurable_pi_apply i).comp measurable_snd
    have h : (fun x : Coordinates p.1 × (OrdinaryRootBlackSlot p.1 p.2 → FiniteTree) =>
        ordinaryOrderedFiniteChildren k ⟨p,x⟩ j) = F := funext fun _ => dite_eq_left hp
    exact h.symm ▸ hm
  · have h : (fun x : Coordinates p.1 × (OrdinaryRootBlackSlot p.1 p.2 → FiniteTree) =>
        ordinaryOrderedFiniteChildren k ⟨p,x⟩ j) =
          fun _ => (⟨.nil,WP.V5.BC.emptyCoordinates⟩ : FiniteTree) := by
      funext
      exact dite_eq_right hp
    exact h.symm ▸ measurable_const

/-- The actual finite-root degree slice. -/
def ordinaryRootOffspringCountSet (k : ℕ) : Set OrdinaryRootForest :=
  {r | (ordinaryRootBlackOrder r.1).length = k}

theorem measurableSet_ordinaryRootOffspringCountSet (k : ℕ) :
    MeasurableSet (ordinaryRootOffspringCountSet k) := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro p
  change MeasurableSet {x : Coordinates p.1 × (OrdinaryRootBlackSlot p.1 p.2 → FiniteTree)
    | (ordinaryRootBlackOrder p).length = k}
  by_cases h : (ordinaryRootBlackOrder p).length = k <;> simp [h]

private theorem ordinaryRootJointComponent_restrict_count (p : OrdinaryRootTag) (k : ℕ) :
    (ordinaryRootJointComponent p).restrict (ordinaryRootOffspringCountSet k) =
      if (ordinaryRootBlackOrder p).length = k then ordinaryRootJointComponent p else 0 := by
  let P := ordinaryRootTagPatch p
  let μ := patchWeight P • patchCellMeasure P
  let ν := Measure.pi fun _ : OrdinaryRootBlackSlot p.1 p.2 => criticalTreeMeasure (Real.pi / 2)
  let inc : Coordinates p.1 × (OrdinaryRootBlackSlot p.1 p.2 → FiniteTree) → OrdinaryRootForest :=
    fun z => ⟨p,z⟩
  have hm : Measurable inc := WP.V5.BC.measurable_sigma_inclusion p
  change ((μ.prod ν).map inc).restrict (ordinaryRootOffspringCountSet k) = _
  rw [Measure.restrict_map hm (measurableSet_ordinaryRootOffspringCountSet k)]
  by_cases h : (ordinaryRootBlackOrder p).length = k
  · have hE : inc ⁻¹' ordinaryRootOffspringCountSet k = univ := by
      ext z
      simp [inc,ordinaryRootOffspringCountSet,h]
    rw [hE,Measure.restrict_univ,ite_eq_left h]
    rfl
  · have hE : inc ⁻¹' ordinaryRootOffspringCountSet k = ∅ := by
      ext z
      simp [inc,ordinaryRootOffspringCountSet,h]
    rw [hE,Measure.restrict_empty,Measure.map_zero,ite_eq_right h]

private theorem ordinaryRootJointComponent_displacements_children (p : OrdinaryRootTag) :
    let k := (ordinaryRootBlackOrder p).length
    (ordinaryRootJointComponent p).map
      (fun r => (ordinaryRootDisplacementVector k r, ordinaryOrderedFiniteChildren k r)) =
      ((ordinaryRootJointComponent p).map (ordinaryRootDisplacementVector k)).prod
        (Measure.pi fun _ : Fin k => criticalTreeMeasure (Real.pi / 2)) := by
  dsimp only
  let k := (ordinaryRootBlackOrder p).length
  let P := ordinaryRootTagPatch p
  let μ := patchWeight P • patchCellMeasure P
  let ν := Measure.pi fun _ : OrdinaryRootBlackSlot p.1 p.2 => criticalTreeMeasure (Real.pi / 2)
  let inc : Coordinates p.1 × (OrdinaryRootBlackSlot p.1 p.2 → FiniteTree) → OrdinaryRootForest :=
    fun z => ⟨p,z⟩
  let F (x : Coordinates p.1) (i : Fin k) := ordinaryAngularOutgoingLabel (i.val + 1) ⟨P,x⟩
  let G (y : OrdinaryRootBlackSlot p.1 p.2 → FiniteTree) (i : Fin k) :=
    y (ordinaryRootBlackOrderEquiv p i)
  have hInc : Measurable inc := WP.V5.BC.measurable_sigma_inclusion p
  have hF : Measurable F := Measurable.of_eval fun i =>
    (measurable_ordinaryAngularOutgoingLabel (i.val + 1)).comp
      (WP.V5.BC.measurable_sigma_inclusion P)
  have hG : Measurable G := Measurable.of_eval fun i => measurable_pi_apply _
  let _ : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let _ : IsProbabilityMeasure ν := inferInstance
  let _ : SigmaFinite (angleVolume P.shape) := by
    change SigmaFinite (volume : Measure (Coordinates P.shape))
    infer_instance
  let _ : SigmaFinite (patchCellMeasure P) := by unfold patchCellMeasure; infer_instance
  let _ : SFinite μ := by dsimp [μ]; infer_instance
  have hTest :
      (fun r => (ordinaryRootDisplacementVector k r,ordinaryOrderedFiniteChildren k r)) ∘ inc =
      Prod.map F G := by
    funext z
    refine Prod.ext rfl ?_
    funext i
    exact dite_eq_left rfl
  have hFirst : ordinaryRootDisplacementVector k ∘ inc = F ∘ Prod.fst := rfl
  change ((μ.prod ν).map inc).map
      (fun r => (ordinaryRootDisplacementVector k r, ordinaryOrderedFiniteChildren k r)) =
    (((μ.prod ν).map inc).map (ordinaryRootDisplacementVector k)).prod
      (Measure.pi fun _ : Fin k => criticalTreeMeasure (Real.pi / 2))
  rw [Measure.map_map ((measurable_ordinaryRootDisplacementVector k).prodMk
      (measurable_ordinaryOrderedFiniteChildren k)) hInc, hTest,
    ← Measure.map_prod_map μ ν hF hG]
  rw [Measure.map_map (measurable_ordinaryRootDisplacementVector k) hInc, hFirst,
    ← Measure.map_map hF measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  rw [ordinaryRootBlackOrder_product_law p]

/-- Disintegrating the original half-type law by ordinary offspring count
leaves the complete original children independent of the original displacement vector. -/
theorem ordinaryCriticalHalf_displacements_children_independent (k : ℕ) :
    let μ := ((criticalTreeMeasure (Real.pi / 2)).map ordinaryRootReadout).restrict
      (ordinaryRootOffspringCountSet k)
    μ.map (fun r => (ordinaryRootDisplacementVector k r, ordinaryOrderedFiniteChildren k r)) =
      (μ.map (ordinaryRootDisplacementVector k)).prod
        (Measure.pi fun _ : Fin k => criticalTreeMeasure (Real.pi / 2)) := by
  dsimp only
  let ν := Measure.pi fun _ : Fin k => criticalTreeMeasure (Real.pi / 2)
  let _ : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let _ : IsProbabilityMeasure ν := inferInstance
  have hf := measurable_ordinaryRootDisplacementVector k
  have hg := measurable_ordinaryOrderedFiniteChildren k
  rw [ordinaryCriticalHalf_map_rootReadout,
    Measure.restrict_sum _ (measurableSet_ordinaryRootOffspringCountSet k)]
  simp_rw [ordinaryRootJointComponent_restrict_count _ k]
  rw [Measure.map_sum (hf.prodMk hg).aemeasurable, Measure.map_sum hf.aemeasurable,
    Measure.prod_sum_left _ ν]
  apply congrArg Measure.sum
  funext p
  by_cases hp : (ordinaryRootBlackOrder p).length = k
  · rw [ite_eq_left hp]
    subst k
    exact ordinaryRootJointComponent_displacements_children p
  · rw [ite_eq_right hp, Measure.map_zero, Measure.map_zero, Measure.zero_prod]


/-- Fix the actual black offspring count and its actual red-leaf mark. -/
def ordinaryRootOffspringMarkSet (mark : ℕ × ℕ) : Set OrdinaryRootForest :=
  {r | ordinaryRootDegreeMark r.1 = mark}

theorem measurableSet_ordinaryRootOffspringMarkSet (mark : ℕ × ℕ) :
    MeasurableSet (ordinaryRootOffspringMarkSet mark) := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro p
  change MeasurableSet {x : Coordinates p.1 × (OrdinaryRootBlackSlot p.1 p.2 → FiniteTree) |
    ordinaryRootDegreeMark p = mark}
  by_cases h : ordinaryRootDegreeMark p = mark <;> simp [h]

private theorem ordinaryRootJointComponent_restrict_mark (p : OrdinaryRootTag) (mark : ℕ × ℕ) :
    (ordinaryRootJointComponent p).restrict (ordinaryRootOffspringMarkSet mark) =
      if ordinaryRootDegreeMark p = mark then ordinaryRootJointComponent p else 0 := by
  let P := ordinaryRootTagPatch p
  let μ := patchWeight P • patchCellMeasure P
  let ν := Measure.pi fun _ : OrdinaryRootBlackSlot p.1 p.2 => criticalTreeMeasure (Real.pi / 2)
  let inc : Coordinates p.1 × (OrdinaryRootBlackSlot p.1 p.2 → FiniteTree) → OrdinaryRootForest :=
    fun z => ⟨p,z⟩
  have hm : Measurable inc := WP.V5.BC.measurable_sigma_inclusion p
  change ((μ.prod ν).map inc).restrict (ordinaryRootOffspringMarkSet mark) = _
  rw [Measure.restrict_map hm (measurableSet_ordinaryRootOffspringMarkSet mark)]
  by_cases h : ordinaryRootDegreeMark p = mark
  · have hE : inc ⁻¹' ordinaryRootOffspringMarkSet mark = univ := by
      ext z
      simp [inc,ordinaryRootOffspringMarkSet,h]
    rw [hE,Measure.restrict_univ,ite_eq_left h]
    rfl
  · have hE : inc ⁻¹' ordinaryRootOffspringMarkSet mark = ∅ := by
      ext z
      simp [inc,ordinaryRootOffspringMarkSet,h]
    rw [hE,Measure.restrict_empty,Measure.map_zero,ite_eq_right h]

/-- At fixed original arity and red bit, the actual ordered spatial
root vector remains independent of the actual full ordered children. -/
theorem ordinaryCriticalHalf_markedDisplacements_children_independent (mark : ℕ × ℕ) :
    let μ := ((criticalTreeMeasure (Real.pi / 2)).map ordinaryRootReadout).restrict
      (ordinaryRootOffspringMarkSet mark)
    μ.map (fun r =>
        (ordinaryRootDisplacementVector mark.1 r, ordinaryOrderedFiniteChildren mark.1 r)) =
      (μ.map (ordinaryRootDisplacementVector mark.1)).prod
        (Measure.pi fun _ : Fin mark.1 => criticalTreeMeasure (Real.pi / 2)) := by
  dsimp only
  let ν := Measure.pi fun _ : Fin mark.1 => criticalTreeMeasure (Real.pi / 2)
  let _ : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let _ : IsProbabilityMeasure ν := inferInstance
  have hf := measurable_ordinaryRootDisplacementVector mark.1
  have hg := measurable_ordinaryOrderedFiniteChildren mark.1
  rw [ordinaryCriticalHalf_map_rootReadout,
    Measure.restrict_sum _ (measurableSet_ordinaryRootOffspringMarkSet mark)]
  simp_rw [ordinaryRootJointComponent_restrict_mark _ mark]
  rw [Measure.map_sum (hf.prodMk hg).aemeasurable,Measure.map_sum hf.aemeasurable,
    Measure.prod_sum_left _ ν]
  apply congrArg Measure.sum
  funext p
  by_cases h : ordinaryRootDegreeMark p = mark
  · rw [ite_eq_left h]
    subst mark
    exact ordinaryRootJointComponent_displacements_children p
  · rw [ite_eq_right h,Measure.map_zero,Measure.map_zero,Measure.zero_prod]


/-- The genuine local root measure at fixed original degree and red bit. -/
def ordinaryMarkedSpatialRootMeasure (mark : ℕ × ℕ) : Measure OrdinaryRootForest :=
  let ν := (criticalTreeMeasure (Real.pi / 2)).map ordinaryRootReadout
  let S := ordinaryRootOffspringMarkSet mark
  (ν S)⁻¹ • ν.restrict S

/-- The actual joint local displacement at fixed original offspring
count and red-leaf bit. -/
def actualMarkedOrdinaryDisplacementLaw (mark : ℕ × ℕ) : Measure (Fin mark.1 → ℝ) :=
  (ordinaryMarkedSpatialRootMeasure mark).map (ordinaryRootDisplacementVector mark.1)

theorem ordinaryRootOffspringMarkSet_mass (mark : ℕ × ℕ) :
    ((criticalTreeMeasure (Real.pi / 2)).map ordinaryRootReadout)
      (ordinaryRootOffspringMarkSet mark) = ordinaryMarkedOffspringWeight mark := by
  let μ := criticalTreeMeasure (Real.pi / 2)
  let ν := μ.map ordinaryRootReadout
  let S := ordinaryRootOffspringMarkSet mark
  have hS := measurableSet_ordinaryRootOffspringMarkSet mark
  let _ : IsProbabilityMeasure μ :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  have hν : ν = Measure.sum ordinaryRootJointComponent := ordinaryCriticalHalf_map_rootReadout
  change ν S = _
  rw [← Measure.restrict_apply_univ, hν,
    Measure.restrict_sum _ hS, Measure.sum_apply _ MeasurableSet.univ]
  unfold ordinaryMarkedOffspringWeight
  simp_rw [ordinaryRootJointComponent_restrict_mark]
  apply tsum_congr
  intro p
  by_cases hp : ordinaryRootDegreeMark p = mark
  · rw [ite_eq_left hp,ite_eq_left hp]
    let P := ordinaryRootTagPatch p
    let M : Measure (Coordinates p.1) := patchWeight P • patchCellMeasure P
    let Q := Measure.pi fun _ : OrdinaryRootBlackSlot p.1 p.2 => μ
    let inc (z : Coordinates p.1 × (OrdinaryRootBlackSlot p.1 p.2 → FiniteTree)) :
        OrdinaryRootForest := ⟨p, z⟩
    let _ : IsProbabilityMeasure Q := inferInstance
    have hQ : Q univ = 1 := measure_univ
    have hIn : Measurable inc := WP.V5.BC.measurable_sigma_inclusion p
    change ((M.prod Q).map inc) univ = _
    rw [Measure.map_apply hIn MeasurableSet.univ, preimage_univ, ← Set.univ_prod_univ,
      Measure.prod_prod, hQ, mul_one]
    change (patchWeight P • patchCellMeasure P) univ = _
    rw [Measure.smul_apply, smul_eq_mul, patchAngularVolume]
  · simp [hp]

/-- Given a genuine marked root event of positive mass, the actual
ordered displacement vector is a probability distribution. -/
theorem actualMarkedOrdinaryDisplacementLaw_isProbability (mark : ℕ × ℕ)
    (h : ordinaryMarkedOffspringWeight mark ≠ 0) :
    IsProbabilityMeasure (actualMarkedOrdinaryDisplacementLaw mark) := by
  let μ := criticalTreeMeasure (Real.pi / 2)
  let ν := μ.map ordinaryRootReadout
  let S := ordinaryRootOffspringMarkSet mark
  let D := ordinaryRootDisplacementVector mark.1
  let _ : IsProbabilityMeasure μ :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let _ : IsFiniteMeasure ν := inferInstance
  have h₀ : ν S ≠ 0 := (ordinaryRootOffspringMarkSet_mass mark).symm ▸ h
  constructor
  change (((ν S)⁻¹ • ν.restrict S).map D) univ = 1
  rw [Measure.map_apply (measurable_ordinaryRootDisplacementVector mark.1) MeasurableSet.univ,
    preimage_univ,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel h₀ (measure_ne_top _ _)]

/-- The normalized root vector still has independent genuine ordered
children under the full local arity-and-red-bit restriction. -/
theorem actualMarkedOrdinaryDisplacementLaw_children (mark : ℕ × ℕ) :
    (ordinaryMarkedSpatialRootMeasure mark).map
      (fun r => (ordinaryRootDisplacementVector mark.1 r,ordinaryOrderedFiniteChildren mark.1 r)) =
    (actualMarkedOrdinaryDisplacementLaw mark).prod
      (Measure.pi fun _ : Fin mark.1 => criticalTreeMeasure (Real.pi / 2)) := by
  let μ := criticalTreeMeasure (Real.pi / 2)
  let Q := Measure.pi fun _ : Fin mark.1 => μ
  let _ : IsProbabilityMeasure μ :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let _ : IsProbabilityMeasure Q := inferInstance
  have hf := measurable_ordinaryRootDisplacementVector mark.1
  have hg := measurable_ordinaryOrderedFiniteChildren mark.1
  unfold actualMarkedOrdinaryDisplacementLaw ordinaryMarkedSpatialRootMeasure
  rw [Measure.map_smul _ (hf.prodMk hg).aemeasurable,
    Measure.map_smul _ hf.aemeasurable,Measure.prod_smul_left]
  exact congrArg _ (ordinaryCriticalHalf_markedDisplacements_children_independent mark)

/-- Each original slot still has the exact unnormalized angular
pushforward on the genuine black-degree and red-bit slice. -/
theorem actualMarkedOrdinaryDisplacementLaw_marginal (mark : ℕ × ℕ) (j : Fin mark.1) :
    let S := ordinaryAngularDegreeSet (mark.1 + 1) ∩ {d : RootBlobSeed | redBit d.1 = mark.2}
    (actualMarkedOrdinaryDisplacementLaw mark).map (fun v => v j) =
      (rootPatchMeasure S)⁻¹ •
        (rootPatchMeasure.restrict S).map (ordinaryAngularOutgoingLabel (j.val+1)) := by
  intro S
  let μ := criticalTreeMeasure (Real.pi / 2)
  let ν := μ.map ordinaryRootReadout
  let P := ordinaryRootPatchReadout
  let K := ordinaryRootOffspringMarkSet mark
  have hS : MeasurableSet S := measurableSet_shapeEvent fun p =>
    (blackPorts p = mark.1+1 ∧ ¬RootPortRed p) ∧ redBit p = mark.2
  have hK : K = P ⁻¹' S := by
    ext r
    have hBlack : ¬RootPortRed (ordinaryRootTagPatch r.1) := by
      change r.1.2.map Sum.inr ≠ some (Sum.inl ())
      cases r.1.2 <;> simp
    have hPos : 0 < blackPorts (ordinaryRootTagPatch r.1) := blackPorts_pos _
    change ordinaryRootDegreeMark r.1 = mark ↔
      (blackPorts (ordinaryRootTagPatch r.1) = mark.1+1 ∧
        ¬RootPortRed (ordinaryRootTagPatch r.1)) ∧ redBit (ordinaryRootTagPatch r.1) = mark.2
    rw [and_iff_left hBlack,ordinaryRootDegreeMark,Prod.mk.injEq,ordinaryRootBlackOrder_length]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by omega,h₂⟩
  have hRoot : ν.map P = cutRootMeasure := by
    rw [Measure.map_map measurable_ordinaryRootPatchReadout measurable_ordinaryRootReadout]
    exact ordinaryCriticalHalf_map_rootPatch
  have hMap : (ν.restrict K).map P = rootPatchMeasure.restrict S := by
    rw [hK,← Measure.restrict_map measurable_ordinaryRootPatchReadout hS,hRoot]
    unfold cutRootMeasure
    rw [Measure.restrict_restrict hS,inter_eq_left.mpr (fun _ h => h.1.2)]
  have hMass : ν K = rootPatchMeasure S := by
    have hP : Measurable P := measurable_ordinaryRootPatchReadout
    calc
      ν K = (ν.restrict K) univ := (Measure.restrict_apply_univ K).symm
      _ = ((ν.restrict K).map P) univ := by
        rw [Measure.map_apply hP MeasurableSet.univ, preimage_univ]
      _ = (rootPatchMeasure.restrict S) univ :=
        congrArg (fun (m : Measure RootBlobSeed) => m univ) hMap
      _ = _ := Measure.restrict_apply_univ S
  let D := ordinaryRootDisplacementVector mark.1
  let f := ordinaryAngularOutgoingLabel (j.val+1)
  have hD := measurable_ordinaryRootDisplacementVector mark.1
  have hf := measurable_ordinaryAngularOutgoingLabel (j.val+1)
  change (((ν K)⁻¹ • ν.restrict K).map D).map (fun v => v j) = _
  rw [Measure.map_map (measurable_pi_apply j) hD]
  change ((ν K)⁻¹ • ν.restrict K).map (f ∘ P) = _
  rw [Measure.map_smul _ (hf.comp measurable_ordinaryRootPatchReadout).aemeasurable,
    ← Measure.map_map hf measurable_ordinaryRootPatchReadout,hMap,hMass]

/-- The genuine signed marginal retains its exact reflection symmetry
when both original local marks are fixed. -/
theorem actualMarkedOrdinaryDisplacementLaw_slot_symmetric (mark : ℕ × ℕ) (j : Fin mark.1) :
    let Q := (actualMarkedOrdinaryDisplacementLaw mark).map (fun v => v j)
    Q.map (fun x : ℝ => -x) = Q := by
  intro Q
  let S := ordinaryAngularDegreeSet (mark.1 + 1) ∩ {d : RootBlobSeed | redBit d.1 = mark.2}
  have h := actualMarkedOrdinaryDisplacementLaw_marginal mark j
  change Q = (rootPatchMeasure S)⁻¹ •
    (rootPatchMeasure.restrict S).map (ordinaryAngularOutgoingLabel (j.val+1)) at h
  rw [h,Measure.map_smul _ measurable_neg.aemeasurable]
  rw [ordinaryAngularOutgoingLabel_degree_redBit_symmetric (mark.1+1) (j.val+1) mark.2
    (by omega) (by omega)]

/-- Each original outgoing slot has zero mean even after fixing its
local red bit, so total red-leaf conditioning introduces no drift. -/
theorem actualMarkedOrdinaryDisplacementLaw_slot_mean_zero (mark : ℕ × ℕ) (j : Fin mark.1) :
    (∫ v : Fin mark.1 → ℝ, v j ∂actualMarkedOrdinaryDisplacementLaw mark) = 0 := by
  let η := actualMarkedOrdinaryDisplacementLaw mark
  let Q := η.map (fun v => v j)
  have hQ : Q.map (fun x : ℝ => -x) = Q := actualMarkedOrdinaryDisplacementLaw_slot_symmetric mark j
  have h := integral_map (μ := Q) measurable_neg.aemeasurable
    (f := (id : ℝ → ℝ)) measurable_id.aestronglyMeasurable
  rw [hQ] at h
  change (∫ x, x ∂Q) = ∫ x, -x ∂Q at h
  rw [integral_neg] at h
  have h₀ : (∫ x, x ∂Q) = 0 := by linarith only [h]
  have hEval : Measurable (fun v : Fin mark.1 → ℝ => v j) := measurable_pi_apply j
  have hIntegral := integral_map (μ := η) hEval.aemeasurable
    (f := (id : ℝ → ℝ)) measurable_id.aestronglyMeasurable
  change (∫ x, x ∂Q) = ∫ v : Fin mark.1 → ℝ, v j ∂η at hIntegral
  exact hIntegral.symm.trans h₀

end WP.V5.Brownian.BC.OrdinaryOffspring
