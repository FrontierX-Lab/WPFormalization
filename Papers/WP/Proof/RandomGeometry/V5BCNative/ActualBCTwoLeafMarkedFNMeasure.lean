import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafCommonChartMeasure

/-! The scalar-coordinate identity pulls back to the genuine marked FN
measure on the exact image of the original two-leaf Brownian cell. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements
open WP.V5.Local.CoreMarking

local instance : Unique (Fin (pantsDimension 0 4)) := by
  change Unique (Fin 1)
  infer_instance

private def bcTwoLeafScalarCoordinates : FNCoordinateSpace 0 4 ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.piUnique (fun _ : Fin (pantsDimension 0 4) => ℝ)).prodCongr
    (MeasurableEquiv.piUnique (fun _ : Fin (pantsDimension 0 4) => ℝ))

private theorem bc_two_leaf_scalar_coordinates_preserving :
    MeasurePreserving bcTwoLeafScalarCoordinates volume volume := by
  exact (volume_preserving_piUnique (fun _ : Fin (pantsDimension 0 4) => ℝ)).prod
    (volume_preserving_piUnique (fun _ : Fin (pantsDimension 0 4) => ℝ))

private theorem bc_two_leaf_flat_fn_readout :
    bcTwoLeafFlatFN = bcTwoLeafScalarCoordinates ∘ Subtype.val := by
  funext z
  have hi : (default : Fin (pantsDimension 0 4)) = ⟨0,by decide⟩ := Subsingleton.elim _ _
  change (z.val.1 ⟨0,by decide⟩,z.val.2 ⟨0,by decide⟩) = (z.val.1 default,z.val.2 default)
  rw [hi]

private theorem bc_two_leaf_flat_fn_measurableEmbedding : MeasurableEmbedding bcTwoLeafFlatFN := by
  rw [bc_two_leaf_flat_fn_readout]
  exact bcTwoLeafScalarCoordinates.measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe (fnPositiveCone_open 0 4).measurableSet)

private theorem bc_two_leaf_flat_fn_measure :
    (positiveCoordinateMeasure 0 4).map bcTwoLeafFlatFN =
      (volume : Measure (ℝ × ℝ)).restrict {z | 0 < z.1} := by
  let V := {z : ℝ × ℝ | 0 < z.1}
  have hV : MeasurableSet V := measurableSet_lt measurable_const measurable_fst
  have hCone : bcTwoLeafScalarCoordinates ⁻¹' V = fnPositiveCone 0 4 := by
    ext z
    change 0 < z.1 default ↔ ∀ j, 0 < z.1 j
    exact ⟨fun h j => (Subsingleton.elim default j) ▸ h,fun h => h default⟩
  rw [bc_two_leaf_flat_fn_readout,
    ←Measure.map_map bcTwoLeafScalarCoordinates.measurable measurable_subtype_coe,
    positiveCoordinateMeasure_map,←hCone,
    ←Measure.restrict_map bcTwoLeafScalarCoordinates.measurable hV,
    bc_two_leaf_scalar_coordinates_preserving.map_eq]

set_option maxHeartbeats 1000000 in
-- The one-cuff coordinate flattening is composed with the exact marked homeomorphism.
/-- The original size-two angle measure has half the genuine marked FN
measure on the actual original image in a single labelled reference. -/
theorem exists_actual_bc_two_leaf_marked_fn_measure_pushforward
    (hClassical : ClassicalOrientedFiniteEndsMarking) (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (R : FiniteRealization (actualBCTwoLeafTree p)) :
    ∃ E : ReferencePants (actualBCTwoLeafCofinite p R) R.cusps.peripheral 0,
      ∀ (F : ClassicalFNCoordinates E)
        (S : ∀ q : actualBCTwoLeafOpenCell, FiniteRealization (actualBCTwoLeafTree q.1)),
        let Q (q : actualBCTwoLeafOpenCell) :=
          toMarkedClass (bcTwoLeafVaryingMarked hClassical p q.1 hp q.2 R (S q))
        (((volume : Measure (ℝ × ℝ)).comap
          (Subtype.val : actualBCTwoLeafOpenCell → ℝ × ℝ)).map Q) =
          ((2 : ℝ≥0∞)⁻¹) • (markedFNMeasure F).restrict (range Q) := by
  obtain ⟨E,hE⟩ := exists_actual_bc_two_leaf_common_fn_angle_pushforward hClassical p hp R
  refine ⟨E,?_⟩
  intro F S Q
  let G := bcTwoLeafFlatFN ∘ F.chart
  let C := bcTwoLeafCommonFNImage hClassical p hp R F S
  let U := range C
  let V := {z : ℝ × ℝ | 0 < z.1}
  let μ := (volume : Measure (ℝ × ℝ)).comap (Subtype.val : actualBCTwoLeafOpenCell → ℝ × ℝ)
  have hQ : Measurable Q :=
    (continuous_actual_bc_two_leaf_common_marked_class hClassical p hp R S).measurable
  have hG : MeasurableEmbedding G := bc_two_leaf_flat_fn_measurableEmbedding.comp
    F.chart.toMeasurableEquiv.measurableEmbedding
  have hC : MeasurableEmbedding C :=
    measurableEmbedding_bc_two_leaf_common_fn_image hClassical p hp R F S
  have hU : MeasurableSet U := hC.measurableSet_range
  have hUV : U ⊆ V := by
    rintro x ⟨q,rfl⟩
    exact (F.chart (Q q)).property _
  have hPre : G ⁻¹' U = range Q := by
    ext a
    constructor
    · rintro ⟨q,hq⟩
      exact ⟨q,hG.injective hq⟩
    · rintro ⟨q,rfl⟩
      exact ⟨q,rfl⟩
  have hMap : (markedFNMeasure F).map G = (volume : Measure (ℝ × ℝ)).restrict V := by
    rw [markedFNMeasure,Measure.map_map hG.measurable F.chart.symm.continuous.measurable]
    have hg : G ∘ F.chart.symm = bcTwoLeafFlatFN := by
      funext z
      simp [G]
    rw [hg]
    change (positiveCoordinateMeasure 0 4).map bcTwoLeafFlatFN = _
    exact bc_two_leaf_flat_fn_measure
  have hRestricted : ((markedFNMeasure F).restrict (range Q)).map G =
      (volume : Measure (ℝ × ℝ)).restrict U := by
    rw [←hPre,←Measure.restrict_map hG.measurable hU,hMap,
      Measure.restrict_restrict hU,inter_eq_left.mpr hUV]
  change μ.map Q = ((2 : ℝ≥0∞)⁻¹) • (markedFNMeasure F).restrict (range Q)
  apply hG.map_injective
  rw [Measure.map_map hG.measurable hQ,Measure.map_smul _ hG.measurable.aemeasurable,hRestricted]
  exact hE F S

/-- The original labelled size-two coefficient gives full actual marked
FN measure per retained cusp permutation on its original image. -/
theorem exists_actual_bc_two_leaf_labelled_marked_fn_pushforward
    (hClassical : ClassicalOrientedFiniteEndsMarking) (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (R : FiniteRealization (actualBCTwoLeafTree p)) :
    ∃ E : ReferencePants (actualBCTwoLeafCofinite p R) R.cusps.peripheral 0,
      ∀ (F : ClassicalFNCoordinates E)
        (S : ∀ q : actualBCTwoLeafOpenCell, FiniteRealization (actualBCTwoLeafTree q.1)),
        let Q (q : actualBCTwoLeafOpenCell) :=
          toMarkedClass (bcTwoLeafVaryingMarked hClassical p q.1 hp q.2 R (S q))
        let μ := (volume : Measure (ℝ × ℝ)).comap (Subtype.val : actualBCTwoLeafOpenCell → ℝ × ℝ)
        let ν : Measure (Equiv.Perm (Fin 2)) := Measure.count
        (labelledChartConstant 2 • μ.prod ν).map (Prod.map Q id) =
          ((markedFNMeasure F).restrict (range Q)).prod ν := by
  obtain ⟨E,hE⟩ := exists_actual_bc_two_leaf_marked_fn_measure_pushforward hClassical p hp R
  refine ⟨E,?_⟩
  intro F S Q μ ν
  have hQ : Measurable Q :=
    (continuous_actual_bc_two_leaf_common_marked_class hClassical p hp R S).measurable
  have hS : MeasurableSet actualBCTwoLeafOpenCell :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
  have hMap : μ.map (Subtype.val : actualBCTwoLeafOpenCell → ℝ × ℝ) =
      (volume : Measure (ℝ × ℝ)).restrict actualBCTwoLeafOpenCell :=
    map_comap_subtype_coe hS volume
  have hSigma : SigmaFinite (μ.map (Subtype.val : actualBCTwoLeafOpenCell → ℝ × ℝ)) := by
    rw [hMap]
    infer_instance
  let _ : SigmaFinite μ := SigmaFinite.of_map μ measurable_subtype_coe.aemeasurable hSigma
  have hProd : (μ.prod ν).map (Prod.map Q id) = (μ.map Q).prod ν := by
    rw [←Measure.map_prod_map μ ν hQ measurable_id,Measure.map_id]
  rw [Measure.map_smul _ (hQ.prodMap measurable_id).aemeasurable,hProd,hE F S,
    Measure.prod_smul_left,smul_smul]
  rw [show labelledChartConstant 2 = (2 : ℝ≥0∞) by norm_num [labelledChartConstant]]
  rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_smul]

end WP.V5.Brownian.BC.FiniteForestGeometry
