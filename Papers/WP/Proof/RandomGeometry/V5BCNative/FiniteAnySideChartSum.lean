import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideJointSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestShapeMeasure
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestFixedAngularImage

/-! The first marginal of the actual candidate is the exact sum of its
fixed original marked charts, one for every discrete patch, tuple of
complete child shapes and original root rank. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteAnySideBaseProposal

open MeasureTheory Set Common VertexRoot FiniteUniformRootMark
open FiniteForestCoding FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry
open scoped ENNReal

def forestChartReadout (p : PatchShape) (a : BlackPort p → Shape) (k : ℕ)
    (z : ForestShapeAngles p a) : MarkedCode :=
  (cyclicMarkedCode^[k]) (fullForestMarkedCode (forestShapeSeed p a z))

theorem measurable_forestChartReadout (p : PatchShape) (a : BlackPort p → Shape) (k : ℕ) :
    Measurable (forestChartReadout p a k) :=
  (measurable_cyclicMarkedCode.iterate k).comp
    (measurable_fullForestMarkedCode.comp (measurable_forestShapeSeed p a))

def afterLeafSuccessorsMark (s : Shape) :
    (k : ℕ) → Mark s ≃ Mark (afterLeafSuccessors s k)
  | 0 => Equiv.refl _
  | k + 1 => (afterLeafSuccessorsMark s k).trans (cyclicMark (afterLeafSuccessors s k))

theorem cyclicMarkedCode_iterate_angles_mark (s : Shape) (x : Coordinates s) (m : Mark s) (k : ℕ) :
    (cyclicMarkedCode^[k]) (⟨s,x,m⟩ : MarkedCode) =
      ⟨afterLeafSuccessors s k,afterLeafSuccessorsCoordinates s k x,afterLeafSuccessorsMark s k m⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl

/-- The original chart sends the angles through the genuine linear
rerooting and sends the mark through the original cyclic vertex/corner map. -/
theorem forestChartReadout_fixed_angles_mark (p : PatchShape) (a : BlackPort p → Shape)
    (k : ℕ) (z : ForestShapeAngles p a) :
    forestChartReadout p a k z =
      ⟨afterLeafSuccessors (forestFixedShape p a) k,
        forestFixedAngularReroot p a k (z.1.1,z.2),
        afterLeafSuccessorsMark (forestFixedShape p a) k (forestFixedMark p a z.1.2)⟩ := by
  unfold forestChartReadout forestShapeSeed
  rw [fullForestMarkedCode_fixed_angular_chart,cyclicMarkedCode_iterate_angles_mark]
  rfl

private theorem candidateJoint_first_root_sum (N : ℕ) (hN : 0 < N) :
    (finiteAnySideCandidateJoint N).map Prod.fst =
      (N+1 : ℝ≥0∞)⁻¹ • Measure.sum (fun j : Fin (N+1) =>
        (authorConditionedForestLaw (N+1)).map
          (fun d => (cyclicMarkedCode^[j.val]) (fullForestMarkedCode d))) := by
  let μ := authorConditionedForestLaw (N+1)
  have hμ : (finiteAnySideCandidateJoint N).map Prod.snd = μ := finiteAnySideCandidateJoint_snd N
  letI : IsProbabilityMeasure (finiteAnySideCandidateJoint N) :=
    finiteAnySideCandidateJoint_probability N hN
  letI : IsFiniteMeasure μ := by rw [← hμ]; infer_instance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SFinite μ := inferInstance
  let F (z : FiniteForestSeed × Fin (N+1)) :=
    (cyclicMarkedCode^[z.2.val]) (fullForestMarkedCode z.1)
  have hF : Measurable F := measurable_fst.comp (measurable_cyclicForestReadout N)
  unfold finiteAnySideCandidateJoint
  rw [Measure.map_map measurable_fst (measurable_cyclicForestReadout N)]
  change (μ.prod (uniformForestCycle N)).map F = _
  rw [uniformForestCycle,Measure.prod_smul_right,Measure.map_smul _ hF.aemeasurable]
  congr 1
  change (μ.prod (Measure.sum fun j : Fin (N+1) => Measure.dirac j)).map F = _
  rw [Measure.prod_sum_right,Measure.map_sum hF.aemeasurable]
  congr 1
  funext j
  rw [Measure.prod_dirac,Measure.map_map hF measurable_prodMk_right]
  rfl

/-- Exact original fixed-shape and physical-root chart expansion of the
candidate first marginal. The only remaining measure comparison is the
weighted sum of these actual chart images against the marked code law. -/
theorem finiteAnySideCandidateJoint_first_shape_sum (N : ℕ) (hN : 0 < N) :
    (finiteAnySideCandidateJoint N).map Prod.fst =
      (N+1 : ℝ≥0∞)⁻¹ • Measure.sum (fun k : Fin (N+1) =>
        (rootNormalizer (N+1))⁻¹ • (biasedRootPatchMeasure univ)⁻¹ •
          Measure.sum (fun p : PatchShape => Measure.sum (fun a : BlackPort p → Shape =>
            if forestShapeLeafCount p a = N+1 then
              forestShapeRawWeight p a • (forestShapeAngleMeasure p a).map (forestChartReadout p a k.val)
            else 0))) := by
  rw [candidateJoint_first_root_sum N hN]
  congr 2
  funext k
  let F (d : FiniteForestSeed) := (cyclicMarkedCode^[k.val]) (fullForestMarkedCode d)
  have hF : Measurable F :=
    (measurable_cyclicMarkedCode.iterate k.val).comp measurable_fullForestMarkedCode
  change (authorConditionedForestLaw (N+1)).map F = _
  rw [authorConditionedForestLaw_angular_shape_sum,Measure.map_smul _ hF.aemeasurable,
    Measure.map_smul _ hF.aemeasurable,Measure.map_sum hF.aemeasurable]
  congr 3
  funext p
  rw [Measure.map_sum hF.aemeasurable]
  congr 1
  funext a
  split_ifs
  · rw [Measure.map_smul _ hF.aemeasurable,Measure.map_map hF (measurable_forestShapeSeed p a)]
    rfl
  · exact Measure.map_zero _

end WP.V5.Brownian.BC.FiniteAnySideBaseProposal
