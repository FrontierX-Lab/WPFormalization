import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningMixedCriterion
import Mathlib.MeasureTheory.Function.Jacobian

/-! Exact physical density on the degree-one charts, without
a differential nondegeneracy or cuff normalization hypothesis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Topology
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.CoreMarking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry WP.V5.DenseGeometry
open WP.External WP.External.HyperbolicPacking

namespace WP.V5.CuspOpening

open WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.FiniteForestGeometry
open WP.V5.Brownian.BC.OpeningHead

local notation "Flat(" s ")" => ((Fin 2 × Fin (BinaryTree.numNodes s)) → ℝ)
local notation "I(" n ")" => Fin (pantsDimension 0 (n + 2))

variable {N : ℕ} {R : CofiniteSurfaceGroup}
  {P : PeripheralSystem R.val (N + 2)} {D : ReferencePants R P 0}
  {l : Fin (N + 2) → ℝ}
  (F : BorderedWP.ClassicalFNCoordinates D l)
  (i : ActualFiniteWPLabelledShape N)
  (chart : ActualFiniteWPStrictShapeCell i → BorderedWP.MarkedClass P l)

private def openingSlotEquiv : (I(N) ⊕ I(N)) ≃ Fin 2 × Fin i.1.val.numNodes :=
  Fintype.equivOfCardEq (by
    have hSize (t : Shape) : t.numLeaves = t.numNodes + 1 := by
      induction t with
      | nil => rfl
      | node a l r hl hr => simp only [BinaryTree.numLeaves,BinaryTree.numNodes,hl,hr]; omega
    have he : N = i.1.val.numNodes + 1 := i.1.property.symm.trans (hSize i.1.val)
    have hCount : pantsDimension 0 (N + 2) = i.1.val.numNodes := by
      simp only [pantsDimension]
      omega
    simp [hCount,two_mul])

/-- The physical length and twist slots in a common Euclidean coordinate space. -/
def openingFlattenFN : FNCoordinateSpace 0 (N + 2) ≃L[ℝ] Flat(i.1.val) :=
  (ContinuousLinearEquiv.sumPiEquivProdPi ℝ I(N) I(N) (fun _ => ℝ)).symm.trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin 2 × Fin i.1.val.numNodes => ℝ)
      (openingSlotEquiv i))

private theorem opening_flatten_volume : MeasurePreserving (openingFlattenFN i) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin 2 × Fin i.1.val.numNodes => ℝ)
    (openingSlotEquiv i)).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : I(N) ⊕ I(N) => ℝ))

private theorem opening_flatten_measure (U : Set (BorderedWP.MarkedClass P l))
    (hU : MeasurableSet U) :
    BorderedWP.markedFNMeasure F U =
      volume ((openingFlattenFN i ∘ Subtype.val ∘ F.chart) '' U) := by
  let E := openingFlattenFN i
  have hS : MeasurableEmbedding (Subtype.val :
      PositiveFNDomain 0 (N + 2) → FNCoordinateSpace 0 (N + 2)) :=
    MeasurableEmbedding.subtype_coe (fnPositiveCone_open _ _).measurableSet
  have he : MeasurableEmbedding E := E.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hp : F.chart.symm ⁻¹' U = F.chart '' U :=
    (F.chart.toEquiv.image_eq_preimage_symm U).symm
  rw [BorderedWP.markedFNMeasure,Measure.map_apply F.chart.symm.continuous.measurable hU,
    positiveCoordinateMeasure,Measure.comap_apply _ hS.injective
      (fun _ h => hS.measurableSet_image.mpr h) _ (F.chart.symm.continuous.measurable hU),hp,
    image_comp,image_comp]
  let A := Subtype.val '' (F.chart '' U)
  change volume A = volume (E '' A)
  rw [← (opening_flatten_volume i).map_eq,he.map_apply,preimage_image_eq _ E.injective]

/-- The actual forward absolute Jacobian. It is only evaluated on the open
set of logarithmic coordinates of the strict angular cell. -/
def openingJacobian (z : Flat(i.1.val)) : ℝ≥0∞ :=
  ENNReal.ofReal |((openingFlattenFN i).toContinuousLinearMap.comp
    (fderiv ℝ (openingPhysicalFN F i chart) z)).det|

private theorem opening_log_embedding : MeasurableEmbedding (openingAngleLog i) := by
  let : StandardBorelSpace (ActualFiniteWPStrictShapeCell i) :=
    (CyclicReroot.measurableSet_strictAdmissible i.1.val 0).standardBorel
  apply (opening_angle_log_volume i).1.measurableEmbedding
  intro x y h
  have hr := (actualFiniteWPLogPairFlat i.1.val).injective h
  apply Subtype.ext
  funext j
  exact actual_bc_angle_log_ratios_injOn
    (actual_bc_strict_node_angles _ 0 _ x.property j)
    (actual_bc_strict_node_angles _ 0 _ y.property j) (congrFun hr j)

set_option maxHeartbeats 1400000 in
-- The intrinsic cell and physical FN spaces carry different dependent dimensions.
/-- Exact mixed marked WP volume of every measurable part of an opening cell,
including any critical points of the coordinate map. -/
theorem opening_marked_jacobian (hc : Continuous chart) (hi : Function.Injective chart)
    (hf : ∀ y, HasStrictFDerivAt (openingPhysicalFN F i chart)
      (fderiv ℝ (openingPhysicalFN F i chart) (openingAngleLog i y)) (openingAngleLog i y)) :
    MeasurableEmbedding chart ∧
    ∀ U : Set (ActualFiniteWPStrictShapeCell i), MeasurableSet U →
      BorderedWP.markedFNMeasure F (chart '' U) =
      ∫⁻ z in openingAngleLog i '' U, openingJacobian F i chart z := by
  let : StandardBorelSpace (ActualFiniteWPStrictShapeCell i) :=
    (CyclicReroot.measurableSet_strictAdmissible i.1.val 0).standardBorel
  let : PolishSpace (PositiveFNDomain 0 (N + 2)) := (fnPositiveCone_open _ _).polishSpace
  let : PolishSpace (BorderedWP.MarkedClass P l) := F.chart.isClosedEmbedding.polishSpace
  have hm := hc.measurable.measurableEmbedding hi
  refine ⟨hm,?_⟩
  intro U hU
  let T := openingAngleLog i '' U
  let E := openingFlattenFN i
  let f := E ∘ openingPhysicalFN F i chart
  let f' (z) := E.toContinuousLinearMap.comp (fderiv ℝ (openingPhysicalFN F i chart) z)
  have hT : MeasurableSet T := (opening_log_embedding i).measurableSet_image.mpr hU
  have hd : ∀ z ∈ T, HasFDerivWithinAt f (f' z) T z := by
    rintro _ ⟨y,_,rfl⟩
    exact (E.hasStrictFDerivAt.comp _ (hf y)).hasFDerivAt.hasFDerivWithinAt
  have hInj : InjOn f T := by
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ he
    have h := E.injective he
    rw [opening_physical_fn_apply,opening_physical_fn_apply] at h
    exact congrArg (openingAngleLog i) (hi (F.chart.injective (Subtype.ext h)))
  have hImage : (E ∘ Subtype.val ∘ F.chart) '' (chart '' U) = f '' T := by
    unfold T
    rw [← image_comp,← image_comp]
    apply congrArg (fun g => g '' U)
    funext x
    simp only [Function.comp_apply,f,opening_physical_fn_apply]
  rw [opening_flatten_measure F i _ (hm.measurableSet_image.mpr hU),hImage]
  exact (lintegral_abs_det_fderiv_eq_addHaar_image volume hT hd hInj).symm

/-- For a dominated mixture, the scalar Jacobian estimate is only needed
almost everywhere on the open set and only in one direction. -/
theorem opening_marked_of_jacobian_ge (hc : Continuous chart) (hi : Function.Injective chart)
    (hf : ∀ y, HasStrictFDerivAt (openingPhysicalFN F i chart)
      (fderiv ℝ (openingPhysicalFN F i chart) (openingAngleLog i y)) (openingAngleLog i y))
    (hJ : ∀ᵐ z ∂volume.restrict (range (openingAngleLog i)),
      labelledChartConstant N ≤ openingJacobian F i chart z) :
    (labelledChartConstant N • actualFiniteWPStrictShapeCellMeasure i).map chart ≤
      (BorderedWP.markedFNMeasure F).restrict (range chart) := by
  obtain ⟨hm,hMeasure⟩ := opening_marked_jacobian F i chart hc hi hf
  refine Measure.le_iff.mpr ?_
  intro U hU
  let V := chart ⁻¹' U
  let T := openingAngleLog i '' V
  have hV : MeasurableSet V := hm.measurable hU
  have hS := opening_log_embedding i
  have hT : MeasurableSet T := hS.measurableSet_image.mpr hV
  have hSub : T ⊆ range (openingAngleLog i) := image_subset_range _ _
  have hVol : volume T = actualFiniteWPStrictShapeCellMeasure i V := by
    have h := congrArg (fun m : Measure Flat(i.1.val) => m T) (opening_angle_log_volume i).2.2
    change ((actualFiniteWPStrictShapeCellMeasure i).map (openingAngleLog i)) T =
      (volume.restrict (range (openingAngleLog i))) T at h
    rw [Measure.map_apply hS.measurable hT,Measure.restrict_apply hT,inter_eq_left.mpr hSub,
      show openingAngleLog i ⁻¹' T = V from preimage_image_eq _ hS.injective] at h
    exact h.symm
  have hA : ∀ᵐ z ∂volume.restrict T,
      labelledChartConstant N ≤ openingJacobian F i chart z :=
    ae_mono (Measure.restrict_mono hSub le_rfl) hJ
  rw [Measure.map_apply hm.measurable hU,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply hU,←image_preimage_eq_inter_range,hMeasure _ hV]
  simpa only [setLIntegral_const,hVol] using lintegral_mono_ae hA

end WP.V5.CuspOpening
