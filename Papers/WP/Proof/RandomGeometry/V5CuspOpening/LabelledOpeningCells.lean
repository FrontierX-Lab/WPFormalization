import Papers.WP.Proof.RandomGeometry.V5CuspOpening.ActualWPMixture
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPLabelledShapeCells
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootTv.Borel

/-! Assembly of the positive degree-one branch of (O.1).
Only the strict angle cells of the cusped chart are used. There is no need
for a parametrization or a volume computation on higher degree cells. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.CuspOpening

open Set Function MeasureTheory
open scoped ENNReal
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.FiniteForestGeometry
open WP.V5.DenseGeometry

variable {N : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- The ordered collection of strict cells embeds measurably into the
literal labelled code space, including its cusp permutations. -/
theorem strict_opening_code_embedding (N : ℕ) :
    MeasurableEmbedding (fun q : Σ i : ActualFiniteWPLabelledShape N,
      ActualFiniteWPStrictShapeCell i => actualFiniteWPLabelledShapeCode q.1 q.2) := by
  let (i : ActualFiniteWPLabelledShape N) : StandardBorelSpace (ActualFiniteWPStrictShapeCell i) :=
    (CyclicReroot.measurableSet_strictAdmissible i.1.val 0).standardBorel
  let : StandardBorelSpace (Σ i : ActualFiniteWPLabelledShape N,
      ActualFiniteWPStrictShapeCell i) := RootTV.countableSigma_standardBorel
  have hm : Measurable (fun q : Σ i : ActualFiniteWPLabelledShape N,
      ActualFiniteWPStrictShapeCell i => actualFiniteWPLabelledShapeCode q.1 q.2) :=
    WP.V5.BC.measurable_sigma_sections _ measurable_actual_finite_wp_labelled_shape_code
  apply hm.measurableEmbedding
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have he : i = j := Prod.ext
    (Subtype.ext (congrArg (fun z : FiniteTree × Equiv.Perm (Fin N) => z.1.1) h))
    (congrArg (fun z : FiniteTree × Equiv.Perm (Fin N) => z.2) h)
  subst j
  have hTree : (⟨i.1.val,x.val⟩ : FiniteTree) = ⟨i.1.val,y.val⟩ :=
    congrArg (fun z : FiniteTree × Equiv.Perm (Fin N) => z.1) h
  have hxy : x = y := Subtype.ext (eq_of_heq (Sigma.mk.inj hTree).2)
  rw [hxy]

/-- All measurable strict degree-one charts glue to a total Borel decoder.
Its labelled pushforward is precisely the WP restriction to the union
of these cells, with the original factor 2^(N-1) retained throughout. -/
theorem labelled_opening_chart_assembly
    (ν : Measure Y) (hne : Nonempty Y)
    (chart : ∀ i : ActualFiniteWPLabelledShape N, ActualFiniteWPStrictShapeCell i → Y)
    (hm : ∀ i, Measurable (chart i))
    (hRange : ∀ i, MeasurableSet (range (chart i)))
    (hd : Pairwise (Disjoint on fun i => range (chart i)))
    (hμ : ∀ i, ν.restrict (range (chart i)) =
      (labelledChartConstant N • actualFiniteWPStrictShapeCellMeasure i).map (chart i)) :
    ∃ decode : FiniteTree × Equiv.Perm (Fin N) → Y, Measurable decode ∧
      (∀ i x, decode (actualFiniteWPLabelledShapeCode i x) = chart i x) ∧
      labelledChartConstant N • (labelledCellSum N).map decode =
        ν.restrict (⋃ i, range (chart i)) := by
  let f (q : Σ i : ActualFiniteWPLabelledShape N, ActualFiniteWPStrictShapeCell i) :=
    chart q.1 q.2
  have hf : Measurable f := WP.V5.BC.measurable_sigma_sections _ hm
  obtain ⟨decode,hM,hE⟩ :=
    (strict_opening_code_embedding N).exists_measurable_extend hf (fun _ => hne)
  have hEq (i : ActualFiniteWPLabelledShape N) :
      decode ∘ actualFiniteWPLabelledShapeCode i = chart i :=
    funext fun x => congrFun hE ⟨i,x⟩
  refine ⟨decode,hM,fun i x => congrFun (hEq i) x,?_⟩
  rw [Measure.restrict_iUnion hd hRange,← actual_finite_wp_labelled_shape_measure_sum N,
    Measure.map_sum hM.aemeasurable]
  ext A hA
  rw [Measure.smul_apply,Measure.sum_apply _ hA,smul_eq_mul,← ENNReal.tsum_mul_left,
    Measure.sum_apply _ hA]
  apply tsum_congr
  intro i
  rw [Measure.map_map hM (measurable_actual_finite_wp_labelled_shape_code i),hEq i,
    hμ i,Measure.map_smul _ (hm i).aemeasurable,Measure.smul_apply,smul_eq_mul]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry P}
  {H : HyperbolicCurveGeometry G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {B : SourceBundle A hc} {hs : WP.Stable 0 (N + 2)}
  {W : ClassicalWPTypeSource B 0 (N + 2) hs} {F : ClassicalFiniteGeometrySource}

/-- The map on the original WP surface is the positive chart on the
same ordered strict coordinates. Its image law is the normalized
restriction to the degree-one event. This also determines the mass
of the event, without a full positive-chart volume formula. -/
theorem opening_mixture_of_labelled_cells
    (D : ClassicalFiniteWPDictionary B N hs W F)
    (hN : 1 ≤ N) {L : ℝ} (hL : 0 ≤ L)
    (chart : ∀ i : ActualFiniteWPLabelledShape N, ActualFiniteWPStrictShapeCell i →
      G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) L))
    (hm : ∀ i, Measurable (chart i))
    (hRange : ∀ i, MeasurableSet (range (chart i)))
    (hd : Pairwise (Disjoint on fun i => range (chart i)))
    (hμ : ∀ i, (G.wpMeasure 0 (N + 2) (oneBoundaryLengths (N + 2) L)).restrict (range (chart i)) =
      (labelledChartConstant N • actualFiniteWPStrictShapeCellMeasure i).map (chart i)) :
    let ν := G.wpMeasure 0 (N + 2) (oneBoundaryLengths (N + 2) L)
    let E := ⋃ i, range (chart i)
    let p := cuspVolume G 0 (N + 2) / wpVolume G 0 (N + 2) (oneBoundaryLengths (N + 2) L)
    ∃ decode : FiniteTree × Equiv.Perm (Fin N) → G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) L),
      Measurable decode ∧ (∀ i x, decode (actualFiniteWPLabelledShapeCode i x) = chart i x) ∧
      Measure.map (decode ∘ D.encode) (G.wpMeasure 0 (N + 2) (fun _ => 0)) = ν.restrict E ∧
      oneBoundaryWPProbability G (N + 2) L E = ENNReal.ofReal p ∧
      0 ≤ 1-p ∧ 1-p ≤ L^2/16 ∧
      ∃ R : Measure (G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) L)), IsProbabilityMeasure R ∧
        oneBoundaryWPProbability G (N + 2) L =
          ENNReal.ofReal p • Measure.map (decode ∘ D.encode) (wpProbability G 0 (N + 2)) +
            ENNReal.ofReal (1-p) • R := by
  intro ν E p
  have hFin : ν univ ≠ ⊤ := G.finite_volume 0 (N + 2) _ hs (oneBoundaryLengths_nonneg _ _ hL)
  have hPos : 0 < (ν univ).toReal :=
    (WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 (N + 2) hs (by omega)).trans_le
      (htsphere_boundary_volume_proved P G (N + 2) (by omega) _
        (oneBoundaryLengths_nonneg _ _ hL)).1
  have hne : Nonempty (G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) L)) := by
    by_contra h
    have hu : (univ : Set (G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) L))) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun x _ => h ⟨x⟩)
    rw [hu,measure_empty,ENNReal.toReal_zero] at hPos
    exact lt_irrefl _ hPos
  obtain ⟨decode,hM,hDec,hSplit⟩ := labelled_opening_chart_assembly ν hne chart hm hRange hd hμ
  have hRaw := (actual_wp_degree_one_raw_law D decode hM).trans hSplit
  have hF := hM.comp D.measurable_encode
  have hMass := congrArg
    (fun m : Measure (G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) L)) => m univ) hRaw
  simp only [Measure.map_apply hF MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter] at hMass
  obtain ⟨h0,hB⟩ := htsphere_boundary_quadratic_remainder_fixed P G (N + 2) (by omega) L hL
  refine ⟨decode,hM,hDec,hRaw,?_,h0,hB.trans_eq (by ring),?_⟩
  · change (ν univ)⁻¹ * ν E = ENNReal.ofReal
      ((G.wpMeasure 0 (N + 2) (fun _ => 0) univ).toReal / (ν univ).toReal)
    rw [ENNReal.ofReal_div_of_pos hPos,ENNReal.ofReal_toReal hFin,
      ENNReal.ofReal_toReal (G.finite_volume 0 (N + 2) _ hs (by simp)),
      hMass,div_eq_mul_inv,mul_comm]
  · exact actual_wp_opening_probability_mixture_of_dominated (hs := hs) hN
      (decode ∘ D.encode) hF ν hFin (hRaw.le.trans Measure.restrict_le_self)

end WP.V5.CuspOpening
