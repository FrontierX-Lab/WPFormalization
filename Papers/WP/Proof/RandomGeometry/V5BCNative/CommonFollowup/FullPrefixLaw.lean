import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.Results

/-! The same actual sampled whole marked tree, with the old genuine prefix
algorithm and only its coordinate representation changed. The early-tip event
is retained as a cemetery point. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set
open scoped ENNReal

abbrev FullPrefixCarrier (h : ℕ) := Unit ⊕ PrefixData h

def liftPrefixCoordinates (h : ℕ) : WP.V5.BC.PrefixWithCemetery h → FullPrefixCarrier h :=
  Sum.map id (legacyPrefixToData h)

theorem measurable_liftPrefixCoordinates (h : ℕ) : Measurable (liftPrefixCoordinates h) :=
  measurable_id.sumMap (measurable_legacyPrefixToData h)

def actualPrefixCode (h : ℕ) (q : MarkedFiniteTree) : FullPrefixCarrier h :=
  liftPrefixCoordinates h (WP.V5.BC.fullPrefixCode h q)

theorem measurable_actualPrefixCode (h : ℕ) : Measurable (actualPrefixCode h) :=
  (measurable_liftPrefixCoordinates h).comp (WP.V5.BC.measurable_fullPrefixCode h)

def finiteActualPrefixLaw (θ : ℝ) (N h : ℕ) : Measure (FullPrefixCarrier h) :=
  (finiteLivePrefixFromCells θ N h).map Sum.inr +
    WP.V5.BC.finiteCemeteryMass θ N h • Measure.dirac (Sum.inl ())

/-- The finite live/cemetery measure really is the pushforward of the same
canonical whole marked-tree law, not a probability model stipulated afterward. -/
theorem finiteActualPrefixLaw_pushforward (θ : ℝ) (N h : ℕ) :
    (fixedSizeMarkedTreeMeasure θ N).map (actualPrefixCode h) = finiteActualPrefixLaw θ N h := by
  have hc : actualPrefixCode h = liftPrefixCoordinates h ∘ WP.V5.BC.fullPrefixCode h := rfl
  have hl := measurable_liftPrefixCoordinates h
  rw [← legacy_finiteMarkedTreeLaw, hc,
    ← Measure.map_map hl (WP.V5.BC.measurable_fullPrefixCode h),
    WP.V5.BC.finiteMarkedTreeLaw_prefix_pushforward, WP.V5.BC.finitePrefixLaw,
    Measure.map_add _ _ hl, Measure.map_map hl measurable_inr,
    Measure.map_smul _ hl.aemeasurable, Measure.map_dirac' hl]
  rw [finiteActualPrefixLaw, finiteLivePrefixFromCells,
    Measure.map_map measurable_inr (measurable_legacyPrefixToData h)]
  rfl

theorem finiteActualPrefixLaw_probability (θ : SpineType) (N h : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure (finiteActualPrefixLaw θ.val N h) := by
  letI : IsProbabilityMeasure (fixedSizeMarkedTreeMeasure θ.val N) := fixedSizeMarked_probability θ N hN
  rw [← finiteActualPrefixLaw_pushforward]
  infer_instance

/-- Full actual finite-prefix RN comparison: the infinite live law has no
cemetery mass, and the finite cemetery is the original algorithm's early tip. -/
theorem actual_full_prefix_RN (θ : SpineType) (N h : ℕ) :
    (fixedSizeMarkedTreeMeasure θ.val N).map (actualPrefixCode h) =
      ((prefixMeasure h θ.val).withDensity (prefixRNDensity θ.val N h)).map Sum.inr +
        WP.V5.BC.finiteCemeteryMass θ.val N h • Measure.dirac (Sum.inl ()) := by
  rw [finiteActualPrefixLaw_pushforward, finiteActualPrefixLaw, exact_prefix_RN]

/-- The infinite live measure is the finite-dimensional law of the SAME
ordinary strict BC trajectory source, embedded with zero cemetery mass. -/
theorem infinite_full_prefix_source (θ : SpineType) (S : ClassicalSpineSource θ) (h : ℕ) :
    ((WP.V5.BC.infinitePrefixMeasure θ.val h).map (legacyPrefixToData h)).map
      (Sum.inr : PrefixData h → FullPrefixCarrier h) =
      S.probability.map (fun ω => (Sum.inr (takePrefix h ω.val) : FullPrefixCarrier h)) := by
  rw [local_product_markov_cylinders, ← S.cylinders h,
    Measure.map_map measurable_inr (measurable_spinePrefix θ h)]
  rfl


end WP.V5.Brownian.BC.Common.Followup
