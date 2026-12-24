import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteUniformRootMark.JointLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicIncidence.ActualPaired
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCoordinates.Coordinates
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.FreeIff

/-! The physical cyclic successor preserves the original uniform indexed
vertex and corner law and the original strict fixed-size tree law. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Function
open scoped ENNReal

namespace WP.V5.Brownian.BC.FiniteUniformRootMark

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

def cyclicMarkIndex (s : Shape) : Index s ≃ Index (successorShape s) :=
  Equiv.sumCongr (successorCubicEquiv s) (successorLeafEquiv s)

theorem cyclicMarkDegree (s : Shape) (i : Index s) : indexDegree (cyclicMarkIndex s i) = indexDegree i := by
  cases i <;> rfl

def cyclicMarkCorner (s : Shape) :
    (i : Index s) → Fin (indexDegree i) ≃ Fin (indexDegree (cyclicMarkIndex s i))
  | .inl c => if leftSpineCubic s c then (finRotate 3).symm else Equiv.refl _
  | .inr _ => Equiv.refl _

def cyclicMark (s : Shape) : Mark s ≃ Mark (successorShape s) :=
  Equiv.sigmaCongr (cyclicMarkIndex s) (fun i => (cyclicMarkCorner s i).prodCongr (Equiv.refl _))

theorem measurable_cyclicMark (s : Shape) : Measurable (cyclicMark s) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro i
  exact (WP.V5.BC.measurable_sigma_inclusion (cyclicMarkIndex s i)).comp
    (((measurable_of_countable (cyclicMarkCorner s i)).comp measurable_fst).prodMk measurable_snd)

private theorem map_count_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ β) (he : Measurable e) : (Measure.count : Measure α).map e = Measure.count := by
  ext S hS
  rw [Measure.map_apply he hS, Measure.count_apply (he hS), Measure.count_apply hS,
    Set.encard_preimage_of_bijective e.bijective]

private theorem cyclicMarkIndex_measurePreserving (s : Shape) :
    MeasurePreserving (cyclicMarkIndex s) (uniformIndex s) (uniformIndex (successorShape s)) := by
  have hMeas := measurable_of_countable (cyclicMarkIndex s)
  refine ⟨hMeas,?_⟩
  rw [uniformIndex,uniformIndex,successor_numLeaves,Measure.map_smul _ hMeas.aemeasurable,
    map_count_equiv _ hMeas]

private theorem cyclicMarkCorner_measurePreserving (s : Shape) (i : Index s) :
    MeasurePreserving (cyclicMarkCorner s i) (uniformIndexCorner i) (uniformIndexCorner (cyclicMarkIndex s i)) := by
  have hMeas := measurable_of_countable (cyclicMarkCorner s i)
  refine ⟨hMeas,?_⟩
  rw [uniformIndexCorner,uniformIndexCorner,Measure.map_smul _ hMeas.aemeasurable,
    map_count_equiv _ hMeas, cyclicMarkDegree]

theorem cyclicMark_attachCornerPoint (s : Shape) (i : Index s) :
    (attachCornerPoint i).map (cyclicMark s) = attachCornerPoint (cyclicMarkIndex s i) := by
  letI := triangleProbability_probability
  letI := uniformIndexCorner_probability i
  let e := (cyclicMarkCorner s i).prodCongr (Equiv.refl Triangle)
  have he : MeasurePreserving e ((uniformIndexCorner i).prod triangleProbability)
      ((uniformIndexCorner (cyclicMarkIndex s i)).prod triangleProbability) :=
    (cyclicMarkCorner_measurePreserving s i).prod (MeasurePreserving.id triangleProbability)
  unfold attachCornerPoint
  rw [Measure.map_map (measurable_cyclicMark s) (WP.V5.BC.measurable_sigma_inclusion i)]
  let f (x : Fin (indexDegree (cyclicMarkIndex s i)) × Triangle) :
      Mark (successorShape s) := ⟨cyclicMarkIndex s i,x⟩
  have hf : Measurable f := WP.V5.BC.measurable_sigma_inclusion (cyclicMarkIndex s i)
  change ((uniformIndexCorner i).prod triangleProbability).map (f ∘ e) =
    ((uniformIndexCorner (cyclicMarkIndex s i)).prod triangleProbability).map f
  rw [← Measure.map_map hf he.measurable,he.map_eq]

theorem cyclicMark_measurePreserving (s : Shape) :
    MeasurePreserving (cyclicMark s) (markMeasure s) (markMeasure (successorShape s)) := by
  refine ⟨measurable_cyclicMark s,?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_cyclicMark s) hA]
  change (uniformIndex s).bind attachCornerPoint (cyclicMark s ⁻¹' A) =
    (uniformIndex (successorShape s)).bind attachCornerPoint A
  rw [Measure.bind_apply ((measurable_cyclicMark s) hA) (measurable_of_countable _).aemeasurable,
    Measure.bind_apply hA (measurable_of_countable _).aemeasurable]
  have hI := cyclicMarkIndex_measurePreserving s
  rw [← hI.map_eq,lintegral_map (measurable_of_countable _) hI.measurable]
  apply lintegral_congr
  intro i
  rw [← cyclicMark_attachCornerPoint s i,Measure.map_apply (measurable_cyclicMark s) hA]

def cyclicMarkedCode (q : MarkedCode) : MarkedCode :=
  ⟨successorShape q.1,successorCoordinates q.1 q.2.1,cyclicMark q.1 q.2.2⟩

theorem measurable_cyclicMarkedCode : Measurable cyclicMarkedCode := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  exact (WP.V5.BC.measurable_sigma_inclusion (successorShape s)).comp
    (((successorCoordinates s).measurable.comp measurable_fst).prodMk
      ((measurable_cyclicMark s).comp measurable_snd))

private theorem cyclicMarkedCode_attachMark (t : FiniteTree) :
    (attachMark t).map cyclicMarkedCode = attachMark (successorFiniteTree t) := by
  have hMark : Measurable (fun m => (⟨t.1,t.2,m⟩ : MarkedCode)) :=
    (WP.V5.BC.measurable_sigma_inclusion t.1).comp (measurable_const.prodMk measurable_id)
  have hMark' : Measurable (fun m => (⟨(successorFiniteTree t).1,(successorFiniteTree t).2,m⟩ :
      MarkedCode)) :=
    (WP.V5.BC.measurable_sigma_inclusion (successorFiniteTree t).1).comp
      (measurable_const.prodMk measurable_id)
  unfold attachMark
  rw [Measure.map_map measurable_cyclicMarkedCode hMark]
  change (markMeasure t.1).map
    ((fun m => (⟨(successorFiniteTree t).1,(successorFiniteTree t).2,m⟩ : MarkedCode)) ∘ cyclicMark t.1) = _
  rw [← Measure.map_map hMark' (measurable_cyclicMark t.1), (cyclicMark_measurePreserving t.1).map_eq]
  rfl

open Common.Followup

private theorem successor_strict_cell_map (s : Shape) :
    (cellMeasure 0 s).map (successorCoordinates s) = cellMeasure 0 (successorShape s) := by
  let e := successorCoordinates s
  let S := {x : Coordinates s | Common.StrictAdmissible 0 s x}
  let T := {x : Coordinates (successorShape s) | Common.StrictAdmissible 0 (successorShape s) x}
  have hEq : S = e ⁻¹' T := Set.ext fun x => (successorCoordinates_free_iff s x).symm
  rw [Common.Followup.cellMeasure_eq_strict,Common.Followup.cellMeasure_eq_strict]
  change ((WP.V5.BC.angleVolume s).restrict S).map e =
    (WP.V5.BC.angleVolume (successorShape s)).restrict T
  have hMap : (WP.V5.BC.angleVolume s).map e = WP.V5.BC.angleVolume (successorShape s) :=
    (successorCoordinates_measurePreserving s).map_eq
  rw [hEq,← e.restrict_map,hMap]

private theorem measurable_successor_tree : Measurable successorFiniteTree := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  exact (WP.V5.BC.measurable_sigma_inclusion (successorShape s)).comp (successorCoordinates s).measurable

private theorem cyclicTree_measurePreserving (N : ℕ) :
    MeasurePreserving successorFiniteTree (fixedSizeTreeMeasure 0 N) (fixedSizeTreeMeasure 0 N) := by
  let μ (s : Shape) : Measure FiniteTree :=
    if s.numLeaves = N then (cellMeasure 0 s).map (Sigma.mk s) else 0
  refine ⟨measurable_successor_tree,?_⟩
  change ((treeCoefficient N 0)⁻¹ • Measure.sum μ).map successorFiniteTree =
    (treeCoefficient N 0)⁻¹ • Measure.sum μ
  rw [Measure.map_smul _ measurable_successor_tree.aemeasurable,
    Measure.map_sum measurable_successor_tree.aemeasurable]
  congr 1
  calc
    Measure.sum (fun s => (μ s).map successorFiniteTree) =
        Measure.sum (fun s => μ (successorShapeEquiv s)) := by
      congr 1
      funext s
      change (if s.numLeaves = N then (cellMeasure 0 s).map (Sigma.mk s) else 0).map successorFiniteTree =
        if (successorShape s).numLeaves = N then
          (cellMeasure 0 (successorShape s)).map (Sigma.mk (successorShape s)) else 0
      rw [successor_numLeaves]
      split_ifs
      · rw [Measure.map_map measurable_successor_tree (WP.V5.BC.measurable_sigma_inclusion s)]
        change (cellMeasure 0 s).map (Sigma.mk (successorShape s) ∘ successorCoordinates s) = _
        rw [← Measure.map_map (WP.V5.BC.measurable_sigma_inclusion (successorShape s))
          (successorCoordinates s).measurable,successor_strict_cell_map]
      · exact Measure.map_zero _
    _ = _ := Measure.sum_comp_equiv successorShapeEquiv μ

/-- The cyclic physical leaf successor preserves the complete original
finite marked code law, including its uniform vertex, corner and point. -/
theorem cyclicMarkedCode_measurePreserving (N : ℕ) :
    MeasurePreserving cyclicMarkedCode (markedCodeLaw 0 N) (markedCodeLaw 0 N) := by
  refine ⟨measurable_cyclicMarkedCode,?_⟩
  let μ := fixedSizeTreeMeasure 0 N
  ext A hA
  rw [Measure.map_apply measurable_cyclicMarkedCode hA]
  change μ.bind attachMark (cyclicMarkedCode ⁻¹' A) = μ.bind attachMark A
  rw [Measure.bind_apply (measurable_cyclicMarkedCode hA) measurable_attachMark.aemeasurable,
    Measure.bind_apply hA measurable_attachMark.aemeasurable]
  have hTree : MeasurePreserving successorFiniteTree μ μ := cyclicTree_measurePreserving N
  conv_rhs => rw [← hTree.map_eq]
  let f (t : FiniteTree) := (attachMark t) A
  have hf : Measurable f := (Measure.measurable_coe hA).comp measurable_attachMark
  change (∫⁻ a, (attachMark a) (cyclicMarkedCode ⁻¹' A) ∂μ) =
    ∫⁻ a, f a ∂(μ.map successorFiniteTree)
  rw [lintegral_map hf hTree.measurable]
  apply lintegral_congr
  intro t
  dsimp only [f]
  rw [← cyclicMarkedCode_attachMark,Measure.map_apply measurable_cyclicMarkedCode hA]

end WP.V5.Brownian.BC.FiniteUniformRootMark
