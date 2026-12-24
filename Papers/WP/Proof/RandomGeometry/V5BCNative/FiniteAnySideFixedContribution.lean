import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideChartSum

/-! Each genuine first-marginal chart has the exact original product
of its angular image and marked vertex/corner/triangle distribution. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteAnySideBaseProposal

open MeasureTheory Set Common Common.Followup VertexRoot CyclicReroot FiniteUniformRootMark
open FiniteForestCoding FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry
open scoped ENNReal

private theorem measurable_afterLeafSuccessorsMark (s : Shape) (k : ℕ) :
    Measurable (afterLeafSuccessorsMark s k) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih =>
    exact (measurable_cyclicMark (afterLeafSuccessors s k)).comp ih

private theorem measurable_forestFixedMark (p : PatchShape) (a : BlackPort p → Shape) :
    Measurable (forestFixedMark p a) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro i
  let j := forestFixedIndex p a i
  let f (c : Fin (interiorDegree p i)) : Fin (indexDegree j) :=
    ⟨c.val % indexDegree j,Nat.mod_lt _ (indexDegree_pos j)⟩
  change Measurable (fun m : Fin (interiorDegree p i) × Triangle =>
    (⟨j,f m.1,m.2⟩ : Mark (forestFixedShape p a)))
  exact (WP.V5.BC.measurable_sigma_inclusion j).comp
    (((measurable_of_countable f).comp measurable_fst).prodMk measurable_snd)

private def moveMarkLast {A M B : Type*}
    [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace B] :
    (A × M) × B ≃ᵐ (A × B) × M :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl A).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)

private theorem moveMarkLast_measurePreserving {A M B : Type*}
    [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure M) (κ : Measure B)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite κ] :
    MeasurePreserving moveMarkLast ((μ.prod ν).prod κ) ((μ.prod κ).prod ν) :=
  ((measurePreserving_prodAssoc μ κ ν).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := κ))).comp
      (measurePreserving_prodAssoc μ ν κ))

def forestChartMark (p : PatchShape) (a : BlackPort p → Shape) (k : ℕ) :
    PatchRootMark p → Mark (afterLeafSuccessors (forestFixedShape p a) k) :=
  afterLeafSuccessorsMark (forestFixedShape p a) k ∘ forestFixedMark p a

theorem measurable_forestChartMark (p : PatchShape) (a : BlackPort p → Shape) (k : ℕ) :
    Measurable (forestChartMark p a k) :=
  (measurable_afterLeafSuccessorsMark _ k).comp (measurable_forestFixedMark p a)

/-- For any actual fixed chart, the density in its angle coordinates is
the original volume restricted to the true chart image. Its mark retains
the same independent original corner/triangle kernel. -/
theorem forestChartReadout_map_product (p : PatchShape) (a : BlackPort p → Shape) (k : ℕ) :
    (forestShapeAngleMeasure p a).map (forestChartReadout p a k) =
      (((WP.V5.BC.angleVolume (afterLeafSuccessors (forestFixedShape p a) k)).restrict
          ((forestFixedAngularReroot p a k) '' forestFixedAngleDomain p a)).prod
        ((patchRootMarkMeasure p).map (forestChartMark p a k))).map
        (Sigma.mk (afterLeafSuccessors (forestFixedShape p a) k)) := by
  let μ := patchCellMeasure p
  let ν := patchRootMarkMeasure p
  let κ := Measure.pi (fun j : BlackPort p => cellMeasure (Real.pi / 2) (a j))
  let shape := afterLeafSuccessors (forestFixedShape p a) k
  let E := forestFixedAngularReroot p a k
  let G := forestChartMark p a k
  let R : ForestShapeAngles p a ≃ᵐ
      (Coordinates p.shape × (∀ j, Coordinates (a j))) × PatchRootMark p := moveMarkLast
  let F (z : Coordinates shape × Mark shape) : MarkedCode := ⟨shape,z⟩
  have hF : Measurable F := WP.V5.BC.measurable_sigma_inclusion shape
  have hG : Measurable G := measurable_forestChartMark p a k
  letI : SigmaFinite μ := by
    change SigmaFinite ((WP.V5.BC.angleVolume p.shape).restrict {x | BlobPatchCell p x})
    infer_instance
  letI (j : BlackPort p) : SigmaFinite (cellMeasure (Real.pi / 2) (a j)) := by
    rw [Common.Followup.cellMeasure_eq_strict]
    change SigmaFinite ((WP.V5.BC.angleVolume (a j)).restrict _)
    infer_instance
  have hR : MeasurePreserving R (forestShapeAngleMeasure p a) ((μ.prod κ).prod ν) :=
    moveMarkLast_measurePreserving μ ν κ
  have hRead : forestChartReadout p a k = (F ∘ Prod.map E G) ∘ R := by
    funext z
    exact forestChartReadout_fixed_angles_mark p a k z
  have hChart := forestFixedAngularReroot_map_originalCells p a k
  change (μ.prod κ).map E = (WP.V5.BC.angleVolume shape).restrict
    (E '' forestFixedAngleDomain p a) at hChart
  change (forestShapeAngleMeasure p a).map (forestChartReadout p a k) =
    (((WP.V5.BC.angleVolume shape).restrict (E '' forestFixedAngleDomain p a)).prod (ν.map G)).map F
  rw [hRead,← Measure.map_map (hF.comp (E.measurable.prodMap hG)) R.measurable,
    hR.map_eq,← Measure.map_map hF (E.measurable.prodMap hG),
    ← Measure.map_prod_map _ _ E.measurable hG,hChart]

private theorem forestFixedMark_attachInteriorCornerPoint (p : PatchShape) (a : BlackPort p → Shape)
    (i : InteriorIndex p) :
    (attachInteriorCornerPoint p i).map (forestFixedMark p a) =
      attachCornerPoint (forestFixedIndex p a i) := by
  let j := forestFixedIndex p a i
  have hDegree : indexDegree j = interiorDegree p i := forestFixedIndex_degree p a i
  let C := finCongr hDegree.symm
  let E := C.prodCongr (Equiv.refl Triangle)
  have hC : Measurable C := measurable_of_countable C
  have hCount : (Measure.count : Measure (Fin (interiorDegree p i))).map C = Measure.count := by
    ext S hS
    rw [Measure.map_apply hC hS,Measure.count_apply (hC hS),Measure.count_apply hS,
      Set.encard_preimage_of_bijective C.bijective]
  have hWeight : (interiorDegree p i : ℝ≥0∞)⁻¹ = (indexDegree j : ℝ≥0∞)⁻¹ := by rw [hDegree]
  have hCorner : MeasurePreserving C (interiorCornerLaw p i) (uniformIndexCorner j) := by
    refine ⟨hC,?_⟩
    rw [interiorCornerLaw,uniformIndexCorner,Measure.map_smul _ hC.aemeasurable,hCount,hWeight]
  letI := triangleProbability_probability
  letI := interiorCornerLaw_probability p i
  have hE : MeasurePreserving E ((interiorCornerLaw p i).prod triangleProbability)
      ((uniformIndexCorner j).prod triangleProbability) :=
    hCorner.prod (MeasurePreserving.id triangleProbability)
  let f (z : Fin (indexDegree j) × Triangle) : Mark (forestFixedShape p a) := ⟨j,z⟩
  have hf : Measurable f := WP.V5.BC.measurable_sigma_inclusion j
  have hMark : forestFixedMark p a ∘ Sigma.mk i = f ∘ E := by
    funext z
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
    apply Fin.ext
    change z.1.val % indexDegree j = z.1.val
    rw [hDegree,Nat.mod_eq_of_lt z.1.isLt]
  unfold attachInteriorCornerPoint
  rw [Measure.map_map (measurable_forestFixedMark p a) (WP.V5.BC.measurable_sigma_inclusion i),
    hMark,← Measure.map_map hf hE.measurable,hE.map_eq]
  rfl

def afterLeafSuccessorsMarkIndex (s : Shape) :
    (k : ℕ) → Index s ≃ Index (afterLeafSuccessors s k)
  | 0 => Equiv.refl _
  | k + 1 => (afterLeafSuccessorsMarkIndex s k).trans (cyclicMarkIndex (afterLeafSuccessors s k))

private theorem afterLeafSuccessorsMark_attachCornerPoint (s : Shape) (k : ℕ) (i : Index s) :
    (attachCornerPoint i).map (afterLeafSuccessorsMark s k) =
      attachCornerPoint (afterLeafSuccessorsMarkIndex s k i) := by
  induction k with
  | zero => exact Measure.map_id
  | succ k ih =>
    change (attachCornerPoint i).map
      (cyclicMark (afterLeafSuccessors s k) ∘ afterLeafSuccessorsMark s k) = _
    rw [← Measure.map_map (measurable_cyclicMark _) (measurable_afterLeafSuccessorsMark s k),
      ih,cyclicMark_attachCornerPoint]
    rfl

def forestChartIndex (p : PatchShape) (a : BlackPort p → Shape) (k : ℕ)
    (i : InteriorIndex p) : Index (afterLeafSuccessors (forestFixedShape p a) k) :=
  afterLeafSuccessorsMarkIndex (forestFixedShape p a) k (forestFixedIndex p a i)

theorem forestChartIndex_injective (p : PatchShape) (a : BlackPort p → Shape) (k : ℕ) :
    Function.Injective (forestChartIndex p a k) :=
  (afterLeafSuccessorsMarkIndex _ _).injective.comp (forestFixedIndex_injective p a)

/-- In a genuine fixed angular chart, the original associated-vertex bias
leaves inverse boundary degree times a single original uniform
corner/triangle kernel at each actual marked interior vertex. -/
theorem forestChartMark_areaBias (p : PatchShape) (a : BlackPort p → Shape) (k : ℕ)
    (hp : 0 < associatedCount p) :
    ENNReal.ofReal (rootBias p) • (patchRootMarkMeasure p).map (forestChartMark p a k) =
      (VertexRoot.totalDegree p : ℝ≥0∞)⁻¹ •
        Measure.sum (fun i => attachCornerPoint (forestChartIndex p a k i)) := by
  have hm := measurable_forestChartMark p a k
  rw [← Measure.map_smul _ hm.aemeasurable,areaBias_patchRootMark_sum p hp,
    Measure.map_smul _ hm.aemeasurable,Measure.map_sum hm.aemeasurable]
  congr 2
  funext i
  unfold forestChartMark
  rw [← Measure.map_map (measurable_afterLeafSuccessorsMark _ _) (measurable_forestFixedMark p a),
    forestFixedMark_attachInteriorCornerPoint,afterLeafSuccessorsMark_attachCornerPoint]
  rfl

end WP.V5.Brownian.BC.FiniteAnySideBaseProposal
