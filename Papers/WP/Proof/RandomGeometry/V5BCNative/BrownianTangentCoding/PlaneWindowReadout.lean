import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneContourChainBorel
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.SourceMarginals
import Papers.WP.Proof.Local.BallBorel.RoundedBallData
import Papers.WP.Proof.Geometry.CompactFiniteApproximation
import Papers.WP.Proof.Geometry.ProperClosedBallBorel
import Papers.WP.Proof.Local.QuotientClassBorel.Restriction

/-! Compact windows of the genuine two-sided contour. Every window carries
its original restricted time measure and its original quotient distances. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric MeasureTheory WP.V5.MeasuredGeometry
open scoped Topology NNReal ENNReal

namespace WP.V5.Brownian.TangentCoding

open WP.V5.Local.BallBorel

private theorem measurable_fixed_compact_code {Ω : Type*} {K : Type}
    [MeasurableSpace Ω] [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (k₀ : K) (μ : Measure K) [IsFiniteMeasure μ]
    (X : Ω → CompactPointedMeasured) (u : ∀ ω, K → X ω)
    (hu : ∀ ω, Continuous (u ω)) (hSurj : ∀ ω, Function.Surjective (u ω))
    (hRoot : ∀ ω, u ω k₀ = (X ω).root)
    (hMass : ∀ ω, μ.map (u ω) = (X ω).measure)
    (hDistances : ∀ s t : K, Measurable (fun ω => dist (u ω s) (u ω t))) :
    Measurable (fun ω => toCompactGHP (X ω)) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose k centers assign hCenter hAssign hNear using fun n => exists_borel_finite_net k₀ (hε n)
  let η n := ε n / ((k n + 1 : ℕ) : ℝ)
  let label n ω (i : Fin (k n + 1)) := u ω (centers n i)
  let ν n := μ.map (assign n)
  let W n := roundedWeights (ν n) (η n)
  let Y n ω := finiteMeasuredBall (k n) (ε n) (hε n)
    (roundedDistanceMatrix (label n ω) (ε n) (hε n)) (W n) (η n)
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  have hY (n : ℕ) : Measurable (fun ω => toCompactGHP (Y n ω)) := by
    have hD : Measurable (fun ω => roundedDistanceMatrix (label n ω) (ε n) (hε n)) := by
      apply Measurable.subtype_mk
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      exact (Nat.measurable_ceil.comp ((hDistances (centers n i) (centers n j)).div_const (ε n))).add
        measurable_const
    exact (measurable_finiteMeasuredBall (k n) (ε n) (hε n) (η n)).comp
      (hD.prodMk measurable_const)
  apply measurable_of_tendsto_metrizable (f := fun n ω => toCompactGHP (Y n ω)) hY
  rw [tendsto_pi_nhds]
  intro ω
  rw [Metric.tendsto_nhds]
  intro b hb
  let a := b / 10
  have ha : 0 < a := div_pos hb (by norm_num)
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (hu ω)) a ha
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hε₀.eventually (gt_mem_nhds (lt_min ha hδ))] with n hn
  have hn' : ε n < min a δ := hn
  have hnA : ε n ≤ a := hn'.le.trans (min_le_left _ _)
  have hη : 0 < η n := div_pos (hε n) (by positivity)
  let _ : IsFiniteMeasure (ν n) := Measure.isFiniteMeasure_map _ _
  have hNearU (t : K) : dist (u ω t) (label n ω (assign n t)) ≤ a :=
    (hU ((hNear n t).trans (hn'.trans_le (min_le_right _ _)))).le
  have hCost : compactGHP (X ω).toPointedMeasured (Y n ω).toPointedMeasured ≤ 5 * a := by
    apply compactGHP_le_of_label_approximation (X ω) (Y n ω) μ (u ω) (assign n)
      (label n ω) id 0 ha ?_ rfl ?_ (hSurj ω) Function.surjective_id hNearU
      (hu ω).measurable (hAssign n) (hMass ω) ?_
    · exact (congrArg (u ω) (hCenter n)).trans (hRoot ω)
    · intro i j
      exact (abs_dist_sub_roundedDistanceMatrix (label n ω) (ε n) (hε n) i j).trans (by linarith)
    · intro S _
      change finiteWeightMeasure (W n) (η n) S ≤ ν n S ∧
        ν n S ≤ finiteWeightMeasure (W n) (η n) S + ENNReal.ofReal a
      have hM := roundedMeasure_comparison (ν n) hη S
      have hB : ((k n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (η n) ≤ ENNReal.ofReal a := by
        have hCast : ENNReal.ofReal (((k n+1 : ℕ) : ℝ)) = ((k n+1 : ℕ) : ℝ≥0∞) := by
          rw [← ENNReal.toReal_natCast (k n+1), ENNReal.ofReal_toReal (by simp)]
        rw [← hCast, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hk : (((k n+1 : ℕ) : ℝ)) ≠ 0 := by positivity
        dsimp only [η]
        rwa [mul_div_cancel₀ _ hk]
      exact ⟨hM.1,hM.2.trans (add_le_add le_rfl hB)⟩
  change dist (toCompactGHP (Y n ω)) (toCompactGHP (X ω)) < b
  have he : compactGHPDistance (toCompactGHP (X ω)) (toCompactGHP (Y n ω)) =
      compactGHP (X ω).toPointedMeasured (Y n ω).toPointedMeasured :=
    CompactGHPQuotient.representative_inf_eq _ _
  rw [dist_comm, CompactProper.compactClassMetric_dist, he]
  exact hCost.trans_lt (by dsimp [a]; linarith)

abbrev PlaneWindowPaths := NonnegativeLifetimePath × C(ℝ,ℝ)

private abbrev WindowTime (n : ℕ) := Icc (-(n : ℝ)) n

private def windowRoot (n : ℕ) : WindowTime n := ⟨0, by
  constructor
  · exact neg_nonpos.mpr (by positivity)
  · positivity⟩

private def windowImage (n : ℕ) (w : PlaneWindowPaths) : Set (PlaneCodeSpace w.1.val w.2) :=
  range (fun t : WindowTime n => planeCodeProjection w.1.val w.2 t)

private def ontoWindow (n : ℕ) (w : PlaneWindowPaths) (t : WindowTime n) : windowImage n w :=
  ⟨planeCodeProjection w.1.val w.2 t, mem_range_self t⟩

private theorem continuous_ontoWindow (n : ℕ) (w : PlaneWindowPaths) : Continuous (ontoWindow n w) :=
  ((continuous_planeCodeProjection w.1.val w.2 w.2.continuous).comp continuous_subtype_val).subtype_mk _

private def windowVolume (n : ℕ) : Measure (WindowTime n) :=
  (volume : Measure ℝ).comap Subtype.val

private instance windowVolume_finite (n : ℕ) : IsFiniteMeasure (windowVolume n) := by
  constructor
  rw [windowVolume, Measure.comap_apply (Subtype.val : WindowTime n → ℝ)
    Subtype.val_injective (fun _ hs =>
    (MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet).measurableSet_image.mpr hs)
    (volume : Measure ℝ) MeasurableSet.univ, image_univ, Subtype.range_coe]
  exact isCompact_Icc.measure_lt_top

/-- The exact compact image of the fixed original time interval, with the
Lebesgue mass of that interval and the original plane root. -/
def planeWindow (n : ℕ) (w : PlaneWindowPaths) : CompactPointedMeasured where
  Carrier := windowImage n w
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := ontoWindow n w (windowRoot n)
  measure := (windowVolume n).map (ontoWindow n w)
  compact := isCompact_iff_compactSpace.mp (isCompact_range
    ((continuous_planeCodeProjection w.1.val w.2 w.2.continuous).comp continuous_subtype_val))
  finite := Measure.isFiniteMeasure_map _ _

private theorem ontoWindow_dist (n : ℕ) (w : PlaneWindowPaths) (s t : WindowTime n) :
    dist (ontoWindow n w s : planeWindow n w) (ontoWindow n w t) =
      (chainEDistance (planeTreeSame w.1.val) (planeCost w.2) s t).toReal := rfl

/-- A bounded interval of the true two-sided code has a Borel pointed
measured class, including the exact quotient metric and exact projected mass. -/
theorem measurable_planeWindow (n : ℕ) :
    Measurable (fun w : PlaneWindowPaths => toCompactGHP (planeWindow n w)) := by
  let _ : CompactSpace (WindowTime n) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine measurable_fixed_compact_code (windowRoot n) (windowVolume n) (planeWindow n) (ontoWindow n)
    (continuous_ontoWindow n) ?_ (fun _ => rfl) (fun _ => rfl) ?_
  · intro w x
    obtain ⟨t,ht⟩ := x.property
    exact ⟨t,Subtype.ext ht⟩
  · intro s t
    let f (w : PlaneWindowPaths) : MarkedPlanePaths := (w,(s:ℝ),(t:ℝ))
    have hf : Measurable f := measurable_id.prodMk measurable_const
    have he : (fun w => dist (ontoWindow n w s : planeWindow n w) (ontoWindow n w t)) =
        (fun q : MarkedPlanePaths =>
          (chainEDistance (planeTreeSame q.1.1.val) (planeCost q.1.2) q.2.1 q.2.2).toReal) ∘ f :=
      funext fun w => ontoWindow_dist n w s t
    rw [he]
    exact (ENNReal.measurable_toReal.comp measurable_marked_plane_chainEDistance).comp hf

/-- The nonnegative lifetime locus of the existing proper original plane
codes. Its subspace measurable structure comes from the two original paths. -/
abbrev NonnegativeProperPlanePaths :=
  {w : ProperPlanePaths // ∀ t, 0 ≤ w.val.1 t}

private def windowParameters (w : NonnegativeProperPlanePaths) : PlaneWindowPaths :=
  (⟨w.val.val.1,w.property⟩,w.val.val.2)

private theorem measurable_windowParameters : Measurable windowParameters := by
  have h : Measurable (fun w : NonnegativeProperPlanePaths => w.val.val) :=
    measurable_subtype_coe.comp measurable_subtype_coe
  exact h.fst.subtype_mk.prodMk h.snd

private theorem window_closedBall_class_eq (w : NonnegativeProperPlanePaths) (n : ℕ) (r : ℝ≥0)
    (hRead : planeCodeProjection w.val.val.1 w.val.val.2 ⁻¹'
      closedBall (planeCodeProjection w.val.val.1 w.val.val.2 0) (r : ℝ) ⊆ Icc (-(n:ℝ)) n) :
    compactBallGHP (planeWindow n (windowParameters w)).toProper r =
      compactBallGHP (labelledPlane w.val) r := by
  let W := planeWindow n (windowParameters w)
  let P := labelledPlane w.val
  let i : W → P := Subtype.val
  have hi : Isometry i := Isometry.of_dist_eq (fun _ _ => rfl)
  have hRoot : i W.root = P.root := rfl
  let B := closedBall P.root (r : ℝ)
  let A := closedBall W.root (r : ℝ)
  have hBall : i ⁻¹' B = A := by
    ext x
    change dist (i x) P.root ≤ (r : ℝ) ↔ dist x W.root ≤ (r : ℝ)
    rw [← hRoot, hi.dist_eq]
  let f : A → B := fun x => ⟨i x.val,(show x.val ∈ i ⁻¹' B from hBall.symm ▸ x.property)⟩
  have hf : Isometry f := Isometry.of_dist_eq (fun x y => hi.dist_eq x.val y.val)
  have hSurj : Function.Surjective f := by
    intro y
    obtain ⟨t,ht⟩ := planeCodeProjection_surjective w.val.val.1 w.val.val.2 y.val
    have hTime : t ∈ Icc (-(n:ℝ)) n := hRead (by
      change planeCodeProjection w.val.val.1 w.val.val.2 t ∈ B
      exact ht.symm ▸ y.property)
    let x : W := ontoWindow n (windowParameters w) ⟨t,hTime⟩
    have hx : i x = y.val := ht
    have hxA : x ∈ A := by
      rw [← hBall]
      change i x ∈ B
      rw [hx]
      exact y.property
    exact ⟨⟨x,hxA⟩,Subtype.ext hx⟩
  let e : A ≃ᵢ B := ⟨Equiv.ofBijective f ⟨hf.injective,hSurj⟩,hf⟩
  apply Quot.sound
  refine ⟨e,Subtype.ext hRoot,?_⟩
  let v : B → P := Subtype.val
  let u : A → W := Subtype.val
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  apply hv.map_injective
  have hu : Measurable u := measurable_subtype_coe
  have hμA := closedBallSpace_measure W.toPointedMeasured r
  have hμB := closedBallSpace_measure P.toPointedMeasured r
  change Measure.map v (Measure.map f (closedBallSpace W.toPointedMeasured r).measure) =
    Measure.map v (closedBallSpace P.toPointedMeasured r).measure
  rw [Measure.map_map hv.measurable hf.continuous.measurable,hμB]
  change Measure.map (i ∘ u) (closedBallSpace W.toPointedMeasured r).measure = P.measure.restrict B
  rw [← Measure.map_map hi.continuous.measurable hu,hμA]
  have hView : (W.measure.map i).restrict B = (W.measure.restrict A).map i := by
    rw [Measure.restrict_map hi.continuous.measurable isClosed_closedBall.measurableSet,hBall]
  rw [←hView]
  have hProj := (continuous_planeCodeProjection w.val.val.1 w.val.val.2 w.val.val.2.continuous).measurable
  have hProjWin : Measurable (ontoWindow n (windowParameters w)) :=
    (continuous_ontoWindow n (windowParameters w)).measurable
  have hMass : W.measure.map i =
      ((volume : Measure ℝ).restrict (Icc (-(n:ℝ)) n)).map
        (planeCodeProjection w.val.val.1 w.val.val.2) := by
    change Measure.map i ((windowVolume n).map (ontoWindow n (windowParameters w))) = _
    rw [Measure.map_map hi.continuous.measurable hProjWin]
    change Measure.map (planeCodeProjection w.val.val.1 w.val.val.2 ∘ Subtype.val)
      (windowVolume n) = _
    rw [← Measure.map_map hProj measurable_subtype_coe,windowVolume,
      map_comap_subtype_coe isClosed_Icc.measurableSet]
  rw [hMass]
  change _ = ((volume : Measure ℝ).map
    (planeCodeProjection w.val.val.1 w.val.val.2)).restrict B
  have hSub : planeCodeProjection w.val.val.1 w.val.val.2 ⁻¹' B ⊆ Icc (-(n:ℝ)) n := hRead
  rw [Measure.restrict_map hProj isClosed_closedBall.measurableSet,
    Measure.restrict_map hProj isClosed_closedBall.measurableSet,
    Measure.restrict_restrict (hProj isClosed_closedBall.measurableSet), inter_eq_left.mpr hSub]

/-- Fixed rooted closed balls of the genuine two-sided Brownian code are
Borel on the nonnegative proper path locus. Every point and every unit of
Lebesgue mass in the ball already occurs in a sufficiently large window. -/
theorem measurable_nonnegative_labelledPlane_closedBall (r : ℝ≥0) :
    Measurable (fun w : NonnegativeProperPlanePaths => compactBallGHP (labelledPlane w.val) r) := by
  let F n (w : NonnegativeProperPlanePaths) :=
    compactBallGHP (planeWindow n (windowParameters w)).toProper r
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  have hF (n : ℕ) : Measurable (F n) := by
    let φ (w : NonnegativeProperPlanePaths) :=
      CompactProper.compactToProperClass (toCompactGHP (planeWindow n (windowParameters w)))
    have hφ : Measurable φ := CompactGlobal.measurable_compactToProperClass.comp
      ((measurable_planeWindow n).comp measurable_windowParameters)
    have h := (measurable_properClosedBall r).comp hφ
    have he : (fun w => WP.V5.Local.Statements.measuredBall (φ w) r) = F n := by
      funext w
      change WP.V5.Local.Statements.measuredBall
        (toProperGHP (planeWindow n (windowParameters w)).toProper) r = F n w
      exact WP.V5.Local.QuotientClassBorel.measuredBall_mk_proved _ r
    exact he ▸ h
  apply measurable_of_tendsto_metrizable (f := F) hF
  rw [tendsto_pi_nhds]
  intro w
  have hBd := w.val.property (r : ℝ)
  obtain ⟨R,hR⟩ := hBd.subset_closedBall (0:ℝ)
  obtain ⟨N,hN⟩ := exists_nat_gt R
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  apply (window_closedBall_class_eq w n r ?_).symm
  intro t ht
  have hValue : |t| ≤ R := by
    have hDist : dist t 0 ≤ R := mem_closedBall.mp (hR ht)
    simpa only [Real.dist_eq,sub_zero] using hDist
  have hLe : R ≤ (n : ℝ) := hN.le.trans (Nat.cast_le.mpr hn)
  exact abs_le.mp (hValue.trans hLe)

end WP.V5.Brownian.TangentCoding
