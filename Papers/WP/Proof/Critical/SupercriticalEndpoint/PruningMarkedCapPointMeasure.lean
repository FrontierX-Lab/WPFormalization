import Papers.WP.Proof.Local.ActualSourceCuspLabels
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCapScorePointProcess
import Papers.WP.Proof.Probability.PoissonClusterMeasurability
import Papers.WP.Proof.Probability.PointMeasureOpenEvaluation
import Papers.WP.Proof.Probability.PointMeasureTopology
import Papers.WP.Proof.RandomGeometry.V5Dense.NativePlanarLengthPoints
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreCapMeans

/-! The original score and mark of each simple geodesic bounding a planar cap,
realized together in the vague space of point measures. -/

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Stage1.PruningCapScoreComparison

open Set _root_.Topology MeasureTheory WP.External WP.Probability WP.RandomGeometry
open WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.EndpointWaists
open scoped _root_.Topology CompactlySupported ENNReal NNReal Classical

/-- The half-line score and the strictly positive mark in Lemma 18.2. -/
abbrev CapScoreMarkSpace := ℝ≥0 × Set.Ioi (0 : ℝ)

instance instLocallyCompactSpaceElemRealIoiOfNat_wPFormalization : LocallyCompactSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace

private lemma capMarkEmbedding_closed (a : Set.Ioi (0 : ℝ)) :
    IsClosedEmbedding (fun x : ℝ≥0 => (x, a)) := by
  refine ⟨isEmbedding_prodMkLeft a, ?_⟩
  have he : range (fun x : ℝ≥0 => (x, a)) = Prod.snd ⁻¹' {a} := by
    ext p
    simp [Prod.ext_iff, eq_comm]
  rw [he]
  exact isClosed_singleton.preimage continuous_snd

private def capMarkEmbedding (a : Set.Ioi (0 : ℝ)) : CocompactMap ℝ≥0 CapScoreMarkSpace where
  toFun x := (x, a)
  continuous_toFun := (capMarkEmbedding_closed a).continuous
  cocompact_tendsto' := (capMarkEmbedding_closed a).tendsto_cocompact

private def markSlicePointMeasure (a : Set.Ioi (0 : ℝ)) (ξ : PointMeasure ℝ≥0) :
    PointMeasure CapScoreMarkSpace := by
  let f : ℝ≥0 → CapScoreMarkSpace := fun x => (x, a)
  have hf : IsClosedEmbedding f := capMarkEmbedding_closed a
  let μ := ξ.toMeasure.map f
  have hfin : IsFiniteMeasureOnCompacts μ := by
    constructor
    intro K hK
    change (Measure.map f ξ.toMeasure) K < ∞
    rw [Measure.map_apply hf.continuous.measurable hK.measurableSet]
    exact (hf.isCompact_preimage hK).measure_lt_top
  letI : IsFiniteMeasureOnCompacts μ := hfin
  refine ⟨μ, inferInstance, inferInstance, ?_⟩
  intro B hB hBc
  change ∃ n : ℕ, (Measure.map f ξ.toMeasure) B = (n : ℝ≥0∞)
  rw [Measure.map_apply hf.continuous.measurable hB]
  apply ξ.integerOnRelCompact _ (hf.continuous.measurable hB)
  exact (hf.isCompact_preimage hBc).of_isClosed_subset isClosed_closure
    (hf.continuous.closure_preimage_subset B)

private theorem markSlicePointMeasure_continuous (a : Set.Ioi (0 : ℝ)) :
    Continuous (markSlicePointMeasure a) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro f
  have he (ξ : PointMeasure ℝ≥0) :
      (∫ x, f x ∂(markSlicePointMeasure a ξ).toMeasure) =
        ∫ x, (f.comp (capMarkEmbedding a)) x ∂ξ.toMeasure := by
    change (∫ x, f x ∂(Measure.map (fun x : ℝ≥0 => (x, a)) ξ.toMeasure)) =
      ∫ x : ℝ≥0, f (x, a) ∂ξ.toMeasure
    exact integral_map (capMarkEmbedding_closed a).continuous.measurable.aemeasurable
      f.continuous.aestronglyMeasurable
  simpa only [Function.comp_def, he] using
    (pointMeasure_compactTest_continuous (f.comp (capMarkEmbedding a)))

private def addMarkedPointMeasure (ξ η : PointMeasure CapScoreMarkSpace) :
    PointMeasure CapScoreMarkSpace := by
  let μ := ξ.toMeasure + η.toMeasure
  have hfin : IsFiniteMeasureOnCompacts μ := by
    constructor
    intro K hK
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩
  letI : IsFiniteMeasureOnCompacts μ := hfin
  refine ⟨μ, inferInstance, inferInstance, ?_⟩
  intro B hB hBc
  obtain ⟨m, hm⟩ := ξ.integerOnRelCompact B hB hBc
  obtain ⟨n, hn⟩ := η.integerOnRelCompact B hB hBc
  exact ⟨m + n, by rw [Measure.add_apply, hm, hn, Nat.cast_add]⟩

private theorem addMarkedPointMeasure_toMeasure (ξ η : PointMeasure CapScoreMarkSpace) :
    (addMarkedPointMeasure ξ η).toMeasure = ξ.toMeasure + η.toMeasure := rfl

private theorem addMarkedPointMeasure_continuous :
    Continuous (fun p : PointMeasure CapScoreMarkSpace × PointMeasure CapScoreMarkSpace =>
      addMarkedPointMeasure p.1 p.2) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro f
  have he (ξ η : PointMeasure CapScoreMarkSpace) :
      (∫ x, f x ∂(addMarkedPointMeasure ξ η).toMeasure) =
        (∫ x, f x ∂ξ.toMeasure) + ∫ x, f x ∂η.toMeasure :=
    integral_add_measure f.integrable f.integrable
  simpa only [Function.comp_def, he, Pi.add_def] using
    ((pointMeasure_compactTest_continuous f).comp continuous_fst).add
      ((pointMeasure_compactTest_continuous f).comp continuous_snd)

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G) {g n : ℕ}

private def markedCapSum (X : G.Moduli g n (fun _ => 0)) (hε : 0 < denseEpsilon g n)
    (hS : 0 < denseS P g n) : ℕ → PointMeasure CapScoreMarkSpace
  | 0 => emptyPointMeasure
  | j + 1 => addMarkedPointMeasure (markedCapSum X hε hS j)
      (markSlicePointMeasure ⟨capMark g n (j + 2), by
        unfold capMark
        exact mul_pos hε (by
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) j])⟩
        (planarLengthPointMeasure H X (denseS P g n / ((j : ℝ) + 1))
          (div_pos hS (by positivity)) (j + 2)))

/-- Each physical planar waist contributes its pair of score and mark, with
one unit of mass for each waist even when some pairs of values coincide. -/
def originalMarkedCapPoint (X : G.Moduli g n (fun _ => 0)) : PointMeasure CapScoreMarkSpace :=
  if hε : 0 < denseEpsilon g n then
    if hS : 0 < denseS P g n then markedCapSum H X hε hS (n - 1) else emptyPointMeasure
  else emptyPointMeasure

private theorem markedCapSum_measurable (hε : 0 < denseEpsilon g n)
    (hS : 0 < denseS P g n) (J : ℕ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => markedCapSum H X hε hS J) := by
  induction J with
  | zero => exact measurable_const
  | succ j ih =>
    let : SecondCountableTopology (PointMeasure CapScoreMarkSpace) :=
      (pointMeasure_vague_metrizable_secondCountable CapScoreMarkSpace).2
    exact addMarkedPointMeasure_continuous.measurable.comp (ih.prodMk
      ((markSlicePointMeasure_continuous _).measurable.comp
        (PoissonCluster.pointMeasure_measurable_of_prefix_counts _ (fun t =>
          generalPlanarLengthPointMeasure_prefix_count_measurable H _ _ _ t))))

theorem originalMarkedCapPoint_measurable :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => originalMarkedCapPoint H X) := by
  by_cases hε : 0 < denseEpsilon g n
  · by_cases hS : 0 < denseS P g n
    · simpa only [originalMarkedCapPoint, dite_eq_left hε, dite_eq_left hS] using
        markedCapSum_measurable H hε hS (n - 1)
    · simp only [originalMarkedCapPoint, dite_eq_left hε, dite_eq_right hS, measurable_const]
  · simp only [originalMarkedCapPoint, dite_eq_right hε, measurable_const]

/-- The actual product of a score window and a strictly positive mark window. -/
def capProductWindow (B : RelCompactBorelWindow ℝ≥0)
    (A : RelCompactBorelWindow (Set.Ioi (0 : ℝ))) : RelCompactBorelWindow CapScoreMarkSpace where
  carrier := B.carrier ×ˢ A.carrier
  measurableSet := B.measurableSet.prod A.measurableSet
  compactClosure := by
    rw [closure_prod_eq]
    exact B.compactClosure.prod A.compactClosure

/-- A positive-mark half-open interval, in the topology of the mark space. -/
def capMarkIocWindow (a b : Set.Ioi (0 : ℝ)) : RelCompactBorelWindow (Set.Ioi (0 : ℝ)) where
  carrier := Ioc a b
  measurableSet := measurableSet_Ioc
  compactClosure := by
    have hc : IsCompact (Icc a b) := by
      rw [Subtype.isCompact_iff]
      change IsCompact (Subtype.val '' (Subtype.val ⁻¹' Icc (a : ℝ) (b : ℝ) :
        Set (Set.Ioi (0 : ℝ))))
      rw [image_preimage_eq_of_subset]
      · exact isCompact_Icc
      · intro x hx
        exact ⟨⟨x, a.property.trans_le hx.1⟩, rfl⟩
    exact hc.of_isClosed_subset isClosed_closure (closure_minimal Ioc_subset_Icc_self isClosed_Icc)

private theorem markSlicePointMeasure_apply (a : Set.Ioi (0 : ℝ)) (ξ : PointMeasure ℝ≥0)
    (B : Set ℝ≥0) (A : Set ℝ) (hB : MeasurableSet B) (hA : MeasurableSet A) :
    (markSlicePointMeasure a ξ).toMeasure (B ×ˢ (Subtype.val ⁻¹' A)) =
      if (a : ℝ) ∈ A then ξ.toMeasure B else 0 := by
  change (Measure.map (fun x : ℝ≥0 => (x, a)) ξ.toMeasure) (B ×ˢ (Subtype.val ⁻¹' A)) = _
  rw [Measure.map_apply (capMarkEmbedding_closed a).continuous.measurable
    (hB.prod (hA.preimage measurable_subtype_coe))]
  by_cases ha : (a : ℝ) ∈ A
  · have he : (fun x : ℝ≥0 => (x, a)) ⁻¹' (B ×ˢ (Subtype.val ⁻¹' A)) = B := by
      ext x
      change x ∈ B ∧ (a : ℝ) ∈ A ↔ x ∈ B
      simp [ha]
    simp only [he, ha, ite_true]
  · have he : (fun x : ℝ≥0 => (x, a)) ⁻¹' (B ×ˢ (Subtype.val ⁻¹' A)) = ∅ := by
      ext x
      change x ∈ B ∧ (a : ℝ) ∈ A ↔ x ∈ ∅
      simp [ha]
    simp only [he, ha, ite_false, measure_empty]

private theorem markedCapSum_prefix_mass (X : G.Moduli g n (fun _ => 0))
    (hε : 0 < denseEpsilon g n) (hS : 0 < denseS P g n) (J : ℕ)
    (t : ℝ≥0) (A : Set ℝ) (hA : MeasurableSet A) :
    (markedCapSum H X hε hS J).toMeasure (Iic t ×ˢ (Subtype.val ⁻¹' A)) =
      ((∑ j ∈ Finset.range J, if capMark g n (j + 2) ∈ A then
        H.planarCount X (j + 2) (capScoreRadius P g n (j + 2) t) else 0 : ℕ) : ℝ≥0∞) := by
  classical
  induction J with
  | zero => simp [markedCapSum, emptyPointMeasure]
  | succ j ih =>
    rw [markedCapSum, Finset.sum_range_succ, Nat.cast_add]
    rw [addMarkedPointMeasure_toMeasure, Measure.add_apply, ih, markSlicePointMeasure_apply _ _ _ _ measurableSet_Iic hA]
    push_cast
    congr 1
    by_cases hm : capMark g n (j + 2) ∈ A
    · simp only [hm, ite_true]
      change (planarLengthPointMeasure H X _ _ (j + 2)).toMeasure (nnrealPrefixWindow t).carrier = _
      rw [PointMeasure.count_spec, planarLengthPointMeasure_prefix_count]
      congr 2
      unfold capScoreRadius
      push_cast
      rw [div_div_eq_mul_div]
      congr 1
      ring
    · simp [hm]

/-- The physical rectangle prefix count agrees exactly with the previously
constructed scalar projection on the same mark window. -/
theorem originalMarkedCapPoint_prefix_mass (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ≥0) (A : Set ℝ) (hA : MeasurableSet A) :
    (originalMarkedCapPoint H X).toMeasure (Iic t ×ˢ (Subtype.val ⁻¹' A)) =
      (originalCapScorePoint H X A).toMeasure (Iic t) := by
  classical
  have hp := dense_parameters_positive P g n hg hn
  have he : (originalCapScorePoint H X A).toMeasure (Iic t) = (capScoreCount H X t A : ℝ≥0∞) := by
    change (originalCapScorePoint H X A).toMeasure (nnrealPrefixWindow t).carrier = _
    rw [PointMeasure.count_spec, originalCapScorePoint_prefix_count H hg hn]
  rw [he, originalMarkedCapPoint, dite_eq_left hp.2.1, dite_eq_left hp.2.2.2.2,
    markedCapSum_prefix_mass H X _ _ _ _ _ hA, capScoreCount, capScoreMarkIndices, Finset.sum_filter]

/-- Exact counts for disjoint-rectangle moments, with the same physical caps,
score normalization and positive mark as in the scalar score process. -/
theorem originalMarkedCapPoint_Ioc_count (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (s t : ℝ≥0) (hst : s ≤ t)
    (a b : Set.Ioi (0 : ℝ)) :
    (originalMarkedCapPoint H X).count CapScoreMarkSpace
        (capProductWindow (nnrealIocWindow s t) (capMarkIocWindow a b)) =
      (originalCapScorePoint H X (Ioc (a : ℝ) (b : ℝ))).count ℝ≥0 (nnrealIocWindow s t) := by
  let μ := (originalMarkedCapPoint H X).toMeasure
  let ν := (originalCapScorePoint H X (Ioc (a : ℝ) (b : ℝ))).toMeasure
  let A := (Ioc a b : Set (Set.Ioi (0 : ℝ)))
  have hp (u : ℝ≥0) : μ (Iic u ×ˢ A) = ν (Iic u) := by
    exact originalMarkedCapPoint_prefix_mass H hg hn X u _ measurableSet_Ioc
  have hdis : Disjoint (Iic s) (Ioc s t) :=
    Set.disjoint_left.mpr (fun _ hx hy => hy.1.not_ge hx)
  have hu : (Iic s ×ˢ A) ∪ (Ioc s t ×ˢ A) = Iic t ×ˢ A := by
    rw [← union_prod, Iic_union_Ioc_eq_Iic hst]
  have hμ : μ (Iic t ×ˢ A) = μ (Iic s ×ˢ A) + μ (Ioc s t ×ˢ A) := by
    rw [← hu, measure_union (hdis.set_prod_left A A) (measurableSet_Ioc.prod measurableSet_Ioc)]
  have hν : ν (Iic t) = ν (Iic s) + ν (Ioc s t) := by
    rw [← Iic_union_Ioc_eq_Iic hst, measure_union hdis measurableSet_Ioc]
  have hc : ν (Iic s) ≠ ∞ := (window_measure_lt_top ℝ≥0 ν (nnrealPrefixWindow s)).ne
  have he : μ (Ioc s t ×ˢ A) = ν (Ioc s t) := by
    rw [hp, hp, hν] at hμ
    exact (ENNReal.add_right_inj hc).mp hμ.symm
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [← PointMeasure.count_spec, ← PointMeasure.count_spec]
  exact he

section Native

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups
universe z

variable {H} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

private def nativeMarkedCapSumAtLift (X : G.Moduli g n (fun _ => 0))
    (L : SL2Lift (sourceDeck (A.model g n X).surface))
    (labels : Fin n ≃ ParabolicCuspClass L.group) (hε : 0 < denseEpsilon g n)
    (hS : 0 < denseS P g n) : ℕ → PointMeasure CapScoreMarkSpace
  | 0 => emptyPointMeasure
  | j + 1 => addMarkedPointMeasure (nativeMarkedCapSumAtLift X L labels hε hS j)
      (markSlicePointMeasure ⟨capMark g n (j+2), by
        unfold capMark
        apply mul_pos hε
        push_cast
        linarith [Nat.cast_nonneg (α:=ℝ) j]⟩
        (nativePlanarLengthPointMeasureAtLift A hc T X L labels (j+2) (denseS P g n/((j:ℝ)+1))
          (div_pos hS (by positivity))))

private abbrev nativeMarkedCapSum (X : G.Moduli g n (fun _ => 0)) (hε : 0 < denseEpsilon g n)
    (hS : 0 < denseS P g n) : ℕ → PointMeasure CapScoreMarkSpace :=
  nativeMarkedCapSumAtLift A hc T X (chosenSourceLift (A.model g n X).surface) (β X) hε hS

/-- The physical score-mark process on the supplied coherent lift, with
the same measure of each original marked waist. -/
def nativeMarkedCapPointAtLift (X : G.Moduli g n (fun _ => 0))
    (L : SL2Lift (sourceDeck (A.model g n X).surface))
    (labels : Fin n ≃ ParabolicCuspClass L.group) : PointMeasure CapScoreMarkSpace :=
  if hε : 0 < denseEpsilon g n then
    if hS : 0 < denseS P g n then nativeMarkedCapSumAtLift A hc T X L labels hε hS (n-1)
    else emptyPointMeasure
  else emptyPointMeasure

/-- The actual native point measure on score times positive mark, using
the physical planar cap of each genuine primitive waist. Each contribution
comes from the source on the same original WP sample. -/
def nativeMarkedCapPoint (X : G.Moduli g n (fun _ => 0)) : PointMeasure CapScoreMarkSpace :=
  if hε : 0 < denseEpsilon g n then
    if hS : 0 < denseS P g n then nativeMarkedCapSum A hc T β X hε hS (n-1) else emptyPointMeasure
  else emptyPointMeasure

variable {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T)

include Slices MI in
private theorem nativeMarkedCapSum_measurable (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hLabels : SourceLabelsAgree A hc β W₀ (show WP.Stable g n by unfold WP.Stable; omega))
    (hε : 0 < denseEpsilon g n) (hS : 0 < denseS P g n) (J : ℕ) :
    Measurable (fun X => nativeMarkedCapSum A hc T β X hε hS J) := by
  induction J with
  | zero => exact measurable_const
  | succ j ih =>
    let : SecondCountableTopology (PointMeasure CapScoreMarkSpace) :=
      (pointMeasure_vague_metrizable_secondCountable CapScoreMarkSpace).2
    exact addMarkedPointMeasure_continuous.measurable.comp (ih.prodMk
      ((markSlicePointMeasure_continuous _).measurable.comp
        (nativePlanarLengthPointMeasure_measurable A hc T β (j+2) _ W₀ Slices MI hg hn hLabels
          (div_pos hS (by positivity)))))

include Slices MI in
theorem nativeMarkedCapPoint_measurable (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hLabels : SourceLabelsAgree A hc β W₀ (show WP.Stable g n by unfold WP.Stable; omega)) :
    Measurable (nativeMarkedCapPoint A hc T β) := by
  have hp := dense_parameters_positive P g n (by omega) hn
  have he : nativeMarkedCapPoint A hc T β = fun X => nativeMarkedCapSum A hc T β X hp.2.1 hp.2.2.2.2 (n-1) := by
    funext X
    simp only [nativeMarkedCapPoint,dite_eq_left hp.2.1,dite_eq_left hp.2.2.2.2]
  rw [he]
  exact nativeMarkedCapSum_measurable A hc T β W₀ Slices MI hg hn hLabels hp.2.1 hp.2.2.2.2 (n-1)

include Slices MI in
/-- The same marked point measure on the certified coherent lift of the
original WP sample is Borel. -/
theorem nativeMarkedCapPoint_measurable_of_wp_lift (hg : 2 ≤ g) (hn : 2 ≤ n)
    (labels : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group)
    (hLabels : WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W₀
      (chosenAmbientWPLift W₀ g n) labels (show WP.Stable g n by unfold WP.Stable; omega)) :
    Measurable (fun X => nativeMarkedCapPointAtLift A hc T X
      (chosenAmbientWPLift W₀ g n X) (labels X)) :=
  nativeMarkedCapPoint_measurable A hc T labels W₀ Slices MI hg hn hLabels

private theorem nativeMarkedCapSum_prefix_mass (X : G.Moduli g n (fun _ => 0))
    (hε : 0 < denseEpsilon g n) (hS : 0 < denseS P g n) (J : ℕ)
    (t : ℝ≥0) (M : Set ℝ) (hM : MeasurableSet M) :
    (nativeMarkedCapSum A hc T β X hε hS J).toMeasure (Iic t ×ˢ (Subtype.val ⁻¹' M)) =
      ((∑ j ∈ Finset.range J, if capMark g n (j+2) ∈ M then
        Fintype.card (NativePlanarStarCandidates A hc T β (capScoreRadius P g n (j+2) t) X
          (fun _ : Fin 1 => j+2)) else 0 : ℕ) : ℝ≥0∞) := by
  induction J with
  | zero => simp [nativeMarkedCapSumAtLift,emptyPointMeasure]
  | succ j ih =>
    change (nativeMarkedCapSumAtLift A hc T X (chosenSourceLift (A.model g n X).surface)
      (β X) hε hS (j+1)).toMeasure (Iic t ×ˢ (Subtype.val ⁻¹' M)) = _
    rw [nativeMarkedCapSumAtLift,Finset.sum_range_succ,Nat.cast_add]
    rw [addMarkedPointMeasure_toMeasure,Measure.add_apply,ih,
      markSlicePointMeasure_apply _ _ _ _ measurableSet_Iic hM]
    push_cast
    congr 1
    by_cases hm : capMark g n (j+2) ∈ M
    · simp only [hm,ite_true]
      change (nativePlanarLengthPointMeasure A hc T β X (j+2) _ _).toMeasure
        (nnrealPrefixWindow t).carrier = _
      rw [PointMeasure.count_spec,nativePlanarLengthPointMeasure_prefix_count]
      have he : (t:ℝ)/(denseS P g n/((j:ℝ)+1)) = capScoreRadius P g n (j+2) t := by
        unfold capScoreRadius
        push_cast
        rw [div_div_eq_mul_div]
        congr 1
        ring
      exact congrArg (fun L => (Fintype.card (NativePlanarStarCandidates A hc T β L X
        (fun _ : Fin 1 => j+2)):ℝ≥0∞)) he
    · simp [hm]

/-- The score prefix of the actual marked measure counts exactly the
finite native waists used in the P.1/P.3 mixed moment proofs. -/
theorem nativeMarkedCapPoint_prefix_mass (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ≥0) (M : Set ℝ) (hM : MeasurableSet M) :
    (nativeMarkedCapPoint A hc T β X).toMeasure (Iic t ×ˢ (Subtype.val ⁻¹' M)) =
      (Fintype.card (NativeScoreCapCandidates A hc T β X t M):ℝ≥0∞) := by
  have hp := dense_parameters_positive P g n hg hn
  rw [nativeMarkedCapPoint,dite_eq_left hp.2.1,dite_eq_left hp.2.2.2.2,
    nativeMarkedCapSum_prefix_mass A hc T β X _ _ _ _ _ hM]
  congr 1
  change _ = Fintype.card (Σ j : ↥(capScoreMarkIndices g n M),
    NativePlanarStarCandidates A hc T β (capScoreRadius P g n (j.val+2) t) X (fun _ : Fin 1 => j.val+2))
  rw [Fintype.card_sigma]
  let f (j : ℕ) := Fintype.card (NativePlanarStarCandidates A hc T β
    (capScoreRadius P g n (j+2) t) X (fun _ : Fin 1 => j+2))
  calc
    _ = ∑ j ∈ capScoreMarkIndices g n M, f j := by
      simp only [capScoreMarkIndices,Finset.sum_filter,f]
    _ = _ := (Finset.sum_coe_sort (capScoreMarkIndices g n M) f).symm

end Native

end WP.V5.Stage1.PruningCapScoreComparison
