import Papers.WP.Proof.RandomGeometry.V5CuspOpening.MeasureMixture
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.PositiveTreeMeasure
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereBoundaryRemainder

/-! Formula (O.1) on the exact moduli WP measures, using the independent
full positive Delaunay chart of Budd–Meeusen–Zonneveld [33, Theorem 1].
The probability normalization, degree-one restriction and residual
measure are proved. The full positive chart reconstruction is an input. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set MeasureTheory
open scoped ENNReal

universe u v w

namespace WP.V5.CuspOpening
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry
open WP.V5.DenseGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {B : SourceBundle A hc} {N : ℕ} {hs : WP.Stable 0 (N+2)}
  {W : ClassicalWPTypeSource B 0 (N+2) hs} {F : ClassicalFiniteGeometrySource}

/-- The actual (paper-index N+2) cap interior WP law with one boundary.
The target is label zero, and the original origin remains a cusp. -/
def oneBoundaryWPProbability (G : WeilPeterssonGeometry.{u,v} P) (n : ℕ) (L : ℝ) :
    Measure (G.Moduli 0 n (oneBoundaryLengths n L)) :=
  let ν := G.wpMeasure 0 n (oneBoundaryLengths n L)
  (ν univ)⁻¹ • ν

/-- The canonical opening: keep the actual old encoding and insert the
two zero-dimensional physical L/2 labels into the positive chart. -/
def openActualWPCusp (D : ClassicalFiniteWPDictionary B N hs W F) {Y : Type*}
    (realize : PositiveOpeningCode N → Y) : G.Moduli 0 (N+2) (fun _ => 0) → Y :=
  realize ∘ openingCodeInsertion N ∘ D.encode

theorem open_actual_wp_cusp_measurable (D : ClassicalFiniteWPDictionary B N hs W F)
    {Y : Type*} [MeasurableSpace Y] (realize : PositiveOpeningCode N → Y)
    (hRealize : Measurable realize) : Measurable (openActualWPCusp D realize) :=
  hRealize.comp ((opening_code_insertion_measurable N).comp D.measurable_encode)

/-- The raw degree-one contribution is produced by the actual positive
cell measure and the old labeled WP pushforward, before normalization.
The remainder is precisely the other positive degree cells. -/
theorem actual_wp_opening_raw_measure_split_on (D : ClassicalFiniteWPDictionary B N hs W F)
    {Y : Type*} [MeasurableSpace Y] {L : ℝ}
    (realize : PositiveOpeningCode N → Y) (hRealize : Measurable realize) (ν : Measure Y)
    (hPositive : Measure.map realize (positiveOpeningMeasure N L) = ν) :
    ν = Measure.map (openActualWPCusp D realize) (G.wpMeasure 0 (N+2) (fun _ => 0)) +
      labelledChartConstant N • Measure.map (realize ∘ Sum.inr) (higherOpeningMeasure N L) := by
  have hmap : Measurable (realize ∘ openingCodeInsertion N) :=
    hRealize.comp (opening_code_insertion_measurable N)
  rw [←hPositive, positiveOpeningMeasure, Measure.map_smul _ hRealize.aemeasurable,
    Measure.map_add _ _ hRealize, smul_add, opening_leaf_measure_eq_insert,
    Measure.map_map hRealize (opening_code_insertion_measurable N),
    Measure.map_map hRealize measurable_inr]
  congr 1
  unfold openActualWPCusp
  rw [show realize ∘ openingCodeInsertion N ∘ D.encode =
    (realize ∘ openingCodeInsertion N) ∘ D.encode from rfl,
    ←Measure.map_map hmap D.measurable_encode, D.labelled_pushforward,
    Measure.map_smul _ hmap.aemeasurable]

theorem actual_wp_opening_raw_measure_split (D : ClassicalFiniteWPDictionary B N hs W F) {L : ℝ}
    (realize : PositiveOpeningCode N → G.Moduli 0 (N+2) (oneBoundaryLengths (N+2) L))
    (hRealize : Measurable realize)
    (hPositive : Measure.map realize (positiveOpeningMeasure N L) =
      G.wpMeasure 0 (N+2) (oneBoundaryLengths (N+2) L)) :
    G.wpMeasure 0 (N+2) (oneBoundaryLengths (N+2) L) =
      Measure.map (openActualWPCusp D realize) (G.wpMeasure 0 (N+2) (fun _ => 0)) +
      labelledChartConstant N • Measure.map (realize ∘ Sum.inr) (higherOpeningMeasure N L) :=
  actual_wp_opening_raw_measure_split_on D realize hRealize _ hPositive

/-- The raw opened degree-one law is dominated by the full actual
bordered WP law. This follows from full-cell realization when available. -/
theorem actual_wp_opening_raw_dominated_of_positive_chart (D : ClassicalFiniteWPDictionary B N hs W F)
    {Y : Type*} [MeasurableSpace Y] {L : ℝ}
    (realize : PositiveOpeningCode N → Y) (hRealize : Measurable realize) (ν : Measure Y)
    (hPositive : Measure.map realize (positiveOpeningMeasure N L) = ν) :
    Measure.map (openActualWPCusp D realize) (G.wpMeasure 0 (N+2) (fun _ => 0)) ≤ ν := by
  rw [actual_wp_opening_raw_measure_split_on D realize hRealize ν hPositive]
  exact Measure.le_add_right le_rfl

/-- The actual raw law of a degree-one chart uses the old labeled chart
constant once, irrespective of the unused positive higher-degree cells. -/
theorem actual_wp_degree_one_raw_law (D : ClassicalFiniteWPDictionary B N hs W F)
    {Y : Type*} [MeasurableSpace Y] (realize : FiniteTree × Equiv.Perm (Fin N) → Y)
    (hRealize : Measurable realize) :
    Measure.map (realize ∘ D.encode) (G.wpMeasure 0 (N+2) (fun _ => 0)) =
      labelledChartConstant N • Measure.map realize (labelledCellSum N) := by
  rw [← Measure.map_map hRealize D.measurable_encode, D.labelled_pushforward,
    Measure.map_smul _ hRealize.aemeasurable]

/-- Formula (O.1) needs only the degree-one domination on the actual
unnormalized bordered WP law, with its own volume ratio. -/
theorem actual_wp_opening_probability_mixture_of_dominated {hs : WP.Stable 0 (N+2)} (hN : 1 ≤ N)
    {Y : Type*} [MeasurableSpace Y] (opening : G.Moduli 0 (N+2) (fun _ => 0) → Y)
    (hOpen : Measurable opening) (ν : Measure Y) (hFinite : ν univ ≠ ⊤)
    (hDom : Measure.map opening (G.wpMeasure 0 (N+2) (fun _ => 0)) ≤ ν) :
    let p := cuspVolume G 0 (N+2) / (ν univ).toReal
    ∃ R : Measure Y, IsProbabilityMeasure R ∧
      (ν univ)⁻¹ • ν = ENNReal.ofReal p • Measure.map opening (wpProbability G 0 (N+2)) +
        ENNReal.ofReal (1-p) • R := by
  have hOld : G.wpMeasure 0 (N+2) (fun _ => 0) univ ≠ 0 := by
    have hvol := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 (N+2) hs (by omega)
    intro hz
    change 0 < (G.wpMeasure 0 (N+2) (fun _ => 0) univ).toReal at hvol
    rw [hz,ENNReal.toReal_zero] at hvol
    exact (lt_irrefl _) hvol
  exact normalize_opening_submeasure (G.wpMeasure 0 (N+2) (fun _ => 0)) ν opening hOpen
    hOld (G.finite_volume 0 (N+2) _ hs (by simp)) hFinite hDom

/-- Open the same old measured chart onto the caller's genuine target
fibre, with its existing unnormalized WP measure. This accommodates the
actual boundary index without changing any of the measured labels. -/
theorem actual_wp_opening_probability_mixture_on
    (D : ClassicalFiniteWPDictionary B N hs W F) (hN : 1 ≤ N)
    {Y : Type*} [MeasurableSpace Y] {L : ℝ}
    (realize : PositiveOpeningCode N → Y) (hRealize : Measurable realize)
    (ν : Measure Y) (hFinite : ν univ ≠ ⊤)
    (hPositive : Measure.map realize (positiveOpeningMeasure N L) = ν) :
    let p := cuspVolume G 0 (N+2) / (ν univ).toReal
    ∃ R : Measure Y, IsProbabilityMeasure R ∧
      (ν univ)⁻¹ • ν = ENNReal.ofReal p •
        Measure.map (openActualWPCusp D realize) (wpProbability G 0 (N+2)) +
        ENNReal.ofReal (1-p) • R := by
  exact actual_wp_opening_probability_mixture_of_dominated (hs:=hs) hN
    (openActualWPCusp D realize) (open_actual_wp_cusp_measurable D realize hRealize) ν hFinite
    (actual_wp_opening_raw_dominated_of_positive_chart D realize hRealize ν hPositive)

/-- The conclusion of (O.1) for actual WP measures. The original
positive chart volume formula is supplied in its independent full-cell
form, including degree greater than one. -/
theorem actual_wp_opening_probability_mixture (D : ClassicalFiniteWPDictionary B N hs W F)
    (hN : 1 ≤ N) {L : ℝ} (hL : 0 ≤ L)
    (realize : PositiveOpeningCode N → G.Moduli 0 (N+2) (oneBoundaryLengths (N+2) L))
    (hRealize : Measurable realize)
    (hPositive : Measure.map realize (positiveOpeningMeasure N L) =
      G.wpMeasure 0 (N+2) (oneBoundaryLengths (N+2) L)) :
    let p := cuspVolume G 0 (N+2)/wpVolume G 0 (N+2) (oneBoundaryLengths (N+2) L)
    ∃ R : Measure (G.Moduli 0 (N+2) (oneBoundaryLengths (N+2) L)), IsProbabilityMeasure R ∧
      oneBoundaryWPProbability G (N+2) L =
        ENNReal.ofReal p • Measure.map (openActualWPCusp D realize) (wpProbability G 0 (N+2)) +
          ENNReal.ofReal (1-p) • R :=
  actual_wp_opening_probability_mixture_on D hN realize hRealize _
    (G.finite_volume 0 (N+2) _ hs (oneBoundaryLengths_nonneg (N+2) L hL)) hPositive

/-- Complete probability identity (O.1), with the quadratic bound
on the defect of its very same WP volume ratio. -/
theorem actual_wp_opening_probability_mixture_quadratic
    (D : ClassicalFiniteWPDictionary B N hs W F)
    (hN : 1 ≤ N) {L : ℝ} (hL : 0 ≤ L)
    (realize : PositiveOpeningCode N → G.Moduli 0 (N+2) (oneBoundaryLengths (N+2) L))
    (hRealize : Measurable realize)
    (hPositive : Measure.map realize (positiveOpeningMeasure N L) =
      G.wpMeasure 0 (N+2) (oneBoundaryLengths (N+2) L)) :
    let p := cuspVolume G 0 (N+2)/wpVolume G 0 (N+2) (oneBoundaryLengths (N+2) L)
    (∃ R : Measure (G.Moduli 0 (N+2) (oneBoundaryLengths (N+2) L)), IsProbabilityMeasure R ∧
      oneBoundaryWPProbability G (N+2) L =
        ENNReal.ofReal p • Measure.map (openActualWPCusp D realize) (wpProbability G 0 (N+2)) +
          ENNReal.ofReal (1-p) • R) ∧
    0 ≤ 1-p ∧ 1-p ≤ L^2/16 := by
  obtain ⟨h0,hBound⟩ := htsphere_boundary_quadratic_remainder_fixed P G (N+2) (by omega) L hL
  exact ⟨actual_wp_opening_probability_mixture D hN hL realize hRealize hPositive,
    h0,hBound.trans_eq (by ring)⟩

end WP.V5.CuspOpening
