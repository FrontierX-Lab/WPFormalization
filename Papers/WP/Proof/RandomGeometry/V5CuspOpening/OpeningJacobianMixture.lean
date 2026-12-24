import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningJacobianDensity

/-! A one-sided scalar Jacobian criterion for the positive WP mixture. -/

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

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry Ψ}
  {H : HyperbolicCurveGeometry G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {N : ℕ} {hs : WP.Stable 0 (N + 2)} {W : ClassicalWPTypeSource B 0 (N + 2) hs}
  (J : ClassicalBorderedTypeSource W) {L : ℝ} (hL : 0 < L)


set_option maxHeartbeats 1700000 in
-- Transfer lower bounds through disjoint marked charts on the original quotient.
/-- On genuine smooth opening charts the entire probability mixture follows
from a single scalar inequality almost everywhere, without any inverse chart,
orientation choice, or rank hypothesis. -/
theorem opening_mixture_of_jacobian_lower_bound (hN : 2 ≤ N) :
    ∃ chart : ∀ i : ActualFiniteWPLabelledShape N, ActualFiniteWPStrictShapeCell i →
      BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) L),
      (∀ i, Continuous (chart i)) ∧ (∀ i, Function.Injective (chart i)) ∧
      (∀ i y, PositiveDegreeOneOpeningGeometry J hL i y
        (J.toOriginal _ (oneBoundaryLengths_nonneg _ _ hL.le)
          (BorderedWP.forgetMarking _ _ (chart i y)))) ∧
      Function.Injective (fun z : Σ i, ActualFiniteWPStrictShapeCell (N := N) i =>
        BorderedWP.forgetMarking _ _ (chart z.1 z.2)) ∧
      ∃ F : ActualFiniteWPLabelledShape N →
          BorderedWP.ClassicalFNCoordinates W.pants (oneBoundaryLengths (N + 2) L),
      (∀ i y, HasStrictFDerivAt (openingPhysicalFN (F i) i (chart i))
        (fderiv ℝ (openingPhysicalFN (F i) i (chart i)) (openingAngleLog i y))
        (openingAngleLog i y)) ∧
      (∀ i (U : Set (ActualFiniteWPStrictShapeCell i)), MeasurableSet U →
        BorderedWP.markedFNMeasure (F i) (chart i '' U) =
          ∫⁻ z in openingAngleLog i '' U, openingJacobian (F i) i (chart i) z) ∧
      ((∀ i, ∀ᵐ z ∂volume.restrict (range (openingAngleLog i)),
        labelledChartConstant N ≤ openingJacobian (F i) i (chart i) z) →
      let D := actualFiniteWPDictionary W
      let l := oneBoundaryLengths (N + 2) L
      let p := cuspVolume G 0 (N + 2) / wpVolume G 0 (N + 2) l
      ∃ decode : FiniteTree × Equiv.Perm (Fin N) → G.Moduli 0 (N + 2) l,
        Measurable decode ∧ Measurable (decode ∘ D.encode) ∧
        (∀ i y, PositiveDegreeOneOpeningGeometry J hL i y
          (decode (actualFiniteWPLabelledShapeCode i y))) ∧
        0 ≤ 1 - p ∧ 1 - p ≤ L ^ 2 / 16 ∧
        ∃ R : Measure (G.Moduli 0 (N + 2) l), IsProbabilityMeasure R ∧
          oneBoundaryWPProbability G (N + 2) L =
            ENNReal.ofReal p • Measure.map (decode ∘ D.encode) (wpProbability G 0 (N + 2)) +
              ENNReal.ofReal (1 - p) • R) := by
  obtain ⟨chart,hc,hi,hg,hu,F,hf,_⟩ := opening_mixture_from_cuff_pairings J hL hN
  have hChart (i) := opening_marked_jacobian (F i) i (chart i) (hc i) (hi i) (hf i)
  refine ⟨chart,hc,hi,hg,hu,F,hf,fun i => (hChart i).2,?_⟩
  intro hJ D l p
  have hSep := opening_separated_of_unmarked_injective J hL (by omega) chart hu
  have hm (i) := (hChart i).1
  let hl := oneBoundaryLengths_nonneg (N + 2) L hL.le
  let E := J.toOriginal l hl
  let q := BorderedWP.forgetMarking W.referencePeripheral l
  let C := J.family.action l hl
  let μ := J.family.measure l hl
  let C₀ := J.family.coordinates l hl
  let φ (i : ActualFiniteWPLabelledShape N) := E ∘ q ∘ chart i
  have hq : Measurable q := BorderedWP.measurable_forgetMarking _ _
  have hφ (i : ActualFiniteWPLabelledShape N) : Measurable (φ i) :=
    E.measurable.comp (hq.comp (hm i).measurable)
  have hQuot (i : ActualFiniteWPLabelledShape N) :=
    BorderedWP.mixed_opening_free_quotient W.referencePeripheral C₀ W.markingGroup C μ
      (J.family.charts l hl) (range (chart i)) (hm i).measurableSet_range
        (fun a ha => hSep i i a (.inl ha))
  have hImg (i : ActualFiniteWPLabelledShape N) :
      range (φ i) = E '' (q '' range (chart i)) := by
    unfold φ
    rw [range_comp,range_comp]
  have hRange (i : ActualFiniteWPLabelledShape N) : MeasurableSet (range (φ i)) := by
    rw [hImg]
    exact E.measurableEmbedding.measurableSet_image.mpr (hQuot i).1
  have hDis : Pairwise (fun i j => Disjoint (range (φ i)) (range (φ j))) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨x,rfl⟩ ⟨y,hy⟩
    obtain ⟨a,ha⟩ := (C.orbit_fibres (chart i x) (chart j y)).mp (E.injective hy.symm)
    exact disjoint_left.mp (hSep i j a (.inr hij)) ⟨chart i x,⟨x,rfl⟩,ha⟩ ⟨y,rfl⟩
  have hμ (i : ActualFiniteWPLabelledShape N) :
      (G.wpMeasure 0 (N + 2) l).restrict (range (φ i)) ≥
        (labelledChartConstant N • actualFiniteWPStrictShapeCellMeasure i).map (φ i) := by
    have hPre : E ⁻¹' range (φ i) = q '' range (chart i) := by
      rw [hImg,preimage_image_eq _ E.injective]
    have hMap : μ.map E = G.wpMeasure 0 (N + 2) l := J.measure_map l hl
    have hDensity := opening_marked_of_jacobian_ge (F i) i (chart i) (hc i) (hi i) (hf i) (hJ i)
    rw [← hMap,Measure.restrict_map E.measurable (hRange i),hPre,(hQuot i).2.2,
      WP.V5.BoundaryRelabelProposal.actual_bordered_markedFNMeasure_independent_twist_origin
        C₀ (F i)]
    have h := Measure.map_mono (Measure.map_mono hDensity hq) E.measurable
    rw [Measure.map_map hq (hm i).measurable,Measure.map_map E.measurable
      (hq.comp (hm i).measurable)] at h
    exact h
  let ν := G.wpMeasure 0 (N + 2) l
  have hFin : ν univ ≠ ⊤ := G.finite_volume _ _ _ hs hl
  have hne : Nonempty (G.Moduli 0 (N + 2) l) :=
    ⟨E (q (C₀.chart.symm ⟨(fun _ => 1,fun _ => 0),fun _ => zero_lt_one⟩))⟩
  let f (z : Σ i : ActualFiniteWPLabelledShape N, ActualFiniteWPStrictShapeCell i) :=
    φ z.1 z.2
  obtain ⟨decode,hM,hE⟩ := (strict_opening_code_embedding N).exists_measurable_extend
    (show Measurable f from WP.V5.BC.measurable_sigma_sections _ hφ) (fun _ => hne)
  have hEq (i : ActualFiniteWPLabelledShape N) :
      decode ∘ actualFiniteWPLabelledShapeCode i = φ i :=
    funext fun x => congrFun hE ⟨i,x⟩
  have hDom : Measure.map (decode ∘ D.encode) (G.wpMeasure 0 (N + 2) (fun _ => 0)) ≤ ν := by
    refine le_trans (b := ν.restrict (⋃ i,range (φ i))) ?_ Measure.restrict_le_self
    rw [actual_wp_degree_one_raw_law D decode hM,Measure.restrict_iUnion hDis hRange,
      ←actual_finite_wp_labelled_shape_measure_sum N,Measure.map_sum hM.aemeasurable]
    refine Measure.le_iff.mpr ?_
    intro U hU
    rw [Measure.smul_apply,Measure.sum_apply _ hU,smul_eq_mul,← ENNReal.tsum_mul_left,
      Measure.sum_apply _ hU]
    apply ENNReal.tsum_le_tsum
    intro i
    have hh := hμ i U
    rw [Measure.map_smul _ (hφ i).aemeasurable,Measure.smul_apply,smul_eq_mul] at hh
    rw [Measure.map_map hM (measurable_actual_finite_wp_labelled_shape_code i),hEq i]
    exact hh
  obtain ⟨h0,hB⟩ := htsphere_boundary_quadratic_remainder_fixed Ψ G (N + 2) (by omega) L hL.le
  have hF := hM.comp D.measurable_encode
  refine ⟨decode,hM,hF,?_,h0,hB.trans_eq (by ring),
    actual_wp_opening_probability_mixture_of_dominated (hs := hs) (by omega)
      (decode ∘ D.encode) hF ν hFin hDom⟩
  intro i y
  rw [show decode (actualFiniteWPLabelledShapeCode i y) = φ i y from congrFun (hEq i) y]
  exact hg i y

end WP.V5.CuspOpening
