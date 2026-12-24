import Papers.WP.Proof.Geometry.CompactBallRestriction.Convergence
import Papers.WP.Proof.Geometry.CompactRadialMeasurability.ScaledRadii
import Papers.WP.Proof.Geometry.ProperClosedBallBorel
import Papers.WP.Proof.Local.QuotientClassBorel.Restriction
import Math.Probability.AlmostSureContinuousMappingMeasure
import Papers.WP.Proof.RandomGeometry.V5BCNative.IntermediateWeakLaw

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

attribute [local instance] WP.V5.Local.DoubleSurface.compactGHP_secondCountable_proved

namespace WP.V5.MeasuredGeometry

open CompactProper CompactBallRestriction CompactGlobal WP.V5.Local.Statements

/-- Take a closed ball in the original ambient metric and restrict the measure. -/
def compactClosedBallClass (r : ℝ≥0) (q : CompactGHP) : CompactGHP :=
  measuredBall (compactToProperClass q) r

theorem compactClosedBallClass_mk (r : ℝ≥0) (X : CompactPointedMeasured) :
    compactClosedBallClass r (toCompactGHP X) = compactBallGHP X.toProper r :=
  WP.V5.Local.QuotientClassBorel.measuredBall_mk_proved X.toProper r

theorem measurable_compactClosedBallClass (r : ℝ≥0) :
    Measurable (compactClosedBallClass r) :=
  (measurable_properClosedBall r).comp measurable_compactToProperClass

/-- The limiting ambient metric only needs a radial geodesic from the root.
The ambient compact spaces approaching it can fail to be length spaces. -/
theorem continuousAt_compactClosedBallClass (r : ℝ≥0) (hr : 0 < r)
    (X : CompactPointedMeasured) (hGeo : RootGeodesic X.toPointedMeasured)
    (hNull : NullRadialBoundary X.toPointedMeasured r) :
    ContinuousAt (compactClosedBallClass r) (toCompactGHP X) := by
  let _ : MetricSpace CompactGHP := compactClassMetric
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hball⟩ := exists_ball_restriction_modulus X r hr hGeo hNull ε hε
  refine ⟨δ,hδ,?_⟩
  intro q hq
  obtain ⟨Y,hY⟩ := Quot.exists_rep q
  change toCompactGHP Y = q at hY
  rw [← hY] at hq ⊢
  have hq' : compactGHP Y.toPointedMeasured X.toPointedMeasured < δ :=
    (CompactGHPQuotient.representative_inf_eq Y X).symm.trans_lt hq
  rw [compactClosedBallClass_mk,compactClosedBallClass_mk]
  exact (CompactGHPQuotient.representative_inf_eq
    (Y.toProper.closedBall r) (X.toProper.closedBall r)).trans_lt (hball Y hq')

/-- A positive distance scaling keeps the original radial geodesics,
rescaling their parametrizing intervals by exactly the distance factor. -/
theorem rootGeodesic_scaleCompact (X : CompactPointedMeasured)
    (a : ℝ) (ha : 0 < a) (b : ℝ≥0) (hX : RootGeodesic X.toPointedMeasured) :
    RootGeodesic (scaleCompact X a ha b).toPointedMeasured := by
  let Y := scaleCompact X a ha b
  intro x
  obtain ⟨γ,hγ,h0,hend⟩ := hX (show X from x)
  let t : Icc (0 : ℝ) (dist Y.root x) → Icc (0 : ℝ) (dist X.root (show X from x)) :=
    fun u => ⟨u.val / a, div_nonneg u.property.1 ha.le,
      (div_le_iff₀ ha).mpr (by
        have hu := u.property.2
        change u.val ≤ a * dist X.root (show X from x) at hu
        simpa only [mul_comm a] using hu)⟩
  refine ⟨fun u => (γ (t u) : Y), Isometry.of_dist_eq ?_, ?_, ?_⟩
  · intro u v
    change a * dist (γ (t u)) (γ (t v)) = |u.val - v.val|
    rw [hγ.dist_eq]
    change a * |u.val / a - v.val / a| = |u.val - v.val|
    rw [← sub_div, abs_div, abs_of_pos ha]
    field_simp
  · have ht : t ⟨0, by simp⟩ = ⟨0, by simp⟩ := Subtype.ext (zero_div a)
    exact (congrArg γ ht).trans h0
  · have ht : t ⟨dist Y.root x, by simp⟩ = ⟨dist X.root (show X from x), by simp⟩ := by
      apply Subtype.ext
      change a * dist X.root (show X from x) / a = dist X.root (show X from x)
      field_simp
    exact (congrArg γ ht).trans hend

/-- An exact null-boundary transfer for the original distance and mass scaling. -/
theorem nullRadialBoundary_scaleCompact (X : CompactPointedMeasured)
    (a : ℝ) (ha : 0 < a) (b r : ℝ≥0)
    (hNull : NullRadialBoundary X.toPointedMeasured (r / a.toNNReal)) :
    NullRadialBoundary (scaleCompact X a ha b).toPointedMeasured r := by
  let Y := scaleProper a ha b X.toProper
  change Y.measure (sphere Y.root (r : ℝ)) = 0
  have hRad : (sphere Y.root (r : ℝ) : Set Y) =
      (sphere X.root ((r / a.toNNReal : ℝ≥0) : ℝ) : Set X) := by
    ext x
    simp only [mem_sphere,NNReal.coe_div,Real.coe_toNNReal _ ha.le]
    change a * dist (show X from x) X.root = (r : ℝ) ↔
      dist (show X from x) X.root = (r : ℝ) / a
    rw [eq_div_iff ha.ne',mul_comm a]
  rw [hRad,scaleProper_measure_apply]
  change (b : ℝ≥0∞) * X.measure (sphere X.root ((r / a.toNNReal : ℝ≥0) : ℝ)) = 0
  rw [hNull,mul_zero]

/-- The weak law of the entire compact class determines the joint law of
any countable family of positive closed-ball restrictions whose limiting
boundary masses vanish. -/
theorem compact_closed_ball_joint_law_of_weak
    {Ω : Type*} [MeasurableSpace Ω] (S : ProbabilityMeasure Ω)
    (X : Ω → CompactPointedMeasured) (hX : Measurable (fun w => toCompactGHP (X w)))
    (hGeo : ∀ᵐ w ∂S.toMeasure, RootGeodesic (X w).toPointedMeasured)
    (r : ℕ → ℝ≥0) (hr : ∀ i, 0 < r i)
    (hNull : ∀ i, ∀ᵐ w ∂S.toMeasure, NullRadialBoundary (X w).toPointedMeasured (r i))
    (U : ℕ → ProbabilityMeasure CompactGHP)
    (hWeak : Tendsto U atTop (𝓝 (S.map (fun w => toCompactGHP (X w))))) :
    Tendsto (fun n => (U n).map (fun q i => compactClosedBallClass (r i) q)) atTop
      (𝓝 (S.map (fun w i => compactBallGHP (X w).toProper (r i)))) := by
  let _ : MetricSpace CompactGHP := compactClassMetric
  let B (q : CompactGHP) (i : ℕ) := compactClosedBallClass (r i) q
  have hB : Measurable B := measurable_pi_iff.mpr (fun i => measurable_compactClosedBallClass (r i))
  have hCont : ∀ᵐ w ∂S.toMeasure, ContinuousAt B (toCompactGHP (X w)) := by
    filter_upwards [hGeo,ae_all_iff.mpr hNull] with w hw hn
    change Tendsto B (𝓝 (toCompactGHP (X w))) (𝓝 (B (toCompactGHP (X w))))
    rw [tendsto_pi_nhds]
    exact fun i => continuousAt_compactClosedBallClass (r i) (hr i) (X w) hw (hn i)
  have ha : ∀ᵐ q ∂(S.map (fun w => toCompactGHP (X w))).toMeasure, ContinuousAt B q := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff hX.aemeasurable (IsGδ.setOfPred_continuousAt B).measurableSet).mpr hCont
  have hTarget : (S.map (fun w => toCompactGHP (X w))).map B =
      S.map (fun w i => compactBallGHP (X w).toProper (r i)) := by
    apply Subtype.ext
    change ((S.map (fun w => toCompactGHP (X w))).map B).toMeasure =
      (S.map (fun w i => compactBallGHP (X w).toProper (r i))).toMeasure
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,Measure.map_map hB hX]
    congr 1
    funext w i
    exact compactClosedBallClass_mk (r i) (X w)
  simpa only [hTarget] using
    WP.Probability.probabilityMeasure_tendsto_map_of_ae_continuous hWeak hB ha

end WP.V5.MeasuredGeometry

namespace WP.V5.Brownian

open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactBallRestriction
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.AnalyticClosure

/-- The normalized Brownian limit at the original intermediate WP size. -/
def intermediateBrownianSphere (R α : ℝ) (hR : 0 < R) (hα : 0 < α)
    (w : LifetimeLabelPaths × I) : CompactPointedMeasured :=
  scaleCompact (originalMeasuredSphereLimitAt 1 zero_lt_one w.1 w.2)
    (R / α * cWP) (mul_pos (div_pos hR hα) actual_cWP_pos) ((cWP * R / α) ^ 4).toNNReal

theorem measurable_intermediateBrownianSphere (R α : ℝ) (hR : 0 < R) (hα : 0 < α) :
    Measurable (fun w => toCompactGHP (intermediateBrownianSphere R α hR hα w)) := by
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  let a := R / α * cWP
  let ha : 0 < a := mul_pos (div_pos hR hα) actual_cWP_pos
  let b := ((cWP * R / α) ^ 4).toNNReal
  exact (compact_ghp_rescale_lipschitz a ha b).continuous.measurable.comp
    (measurable_originalMeasuredSphereLimitAt 1 zero_lt_one)

private theorem intermediate_boundary_radius_eq (R α r : ℝ≥0)
    (hR : 0 < R) (hα : 0 < α) :
    r / (((R : ℝ) / α * cWP).toNNReal) = α * (r / R / cWP.toNNReal) := by
  have hR' : (0 : ℝ) < R := hR
  have hα' : (0 : ℝ) < α := hα
  apply NNReal.coe_injective
  push_cast
  rw [Real.coe_toNNReal _ (mul_pos (div_pos hR' hα') actual_cWP_pos).le,
    Real.coe_toNNReal _ actual_cWP_pos.le]
  field_simp

/-- The common deterministic `α↓0` choice in the proof of §21.1.
For every level, the literal intermediate compact weak law entails the
joint limit of all the prescribed ambient balls. The ratio in the
unscaled sphere is exactly `(R_i/R) α/cWP`. -/
theorem original_intermediate_joint_windows_at_common_good_scales
    (S : ProbabilityMeasure (LifetimeLabelPaths × I))
    (hGeo : ∀ᵐ w ∂S.toMeasure,
      RootGeodesic (originalMeasuredSphereLimitAt 1 zero_lt_one w.1 w.2).toPointedMeasured)
    (R : ℝ≥0) (hR : 0 < R) (r : ℕ → ℝ≥0) (hr : ∀ i, 0 < r i)
    (U : (α : ℝ≥0) → (0 < α) → ℕ → ProbabilityMeasure CompactGHP)
    (hWeak : ∀ α (hα : 0 < α), α < 1 →
      Tendsto (U α hα) atTop
        (𝓝 (S.map (fun w => toCompactGHP (intermediateBrownianSphere R α hR hα w))))) :
    ∃ α : ℕ → ℝ≥0, ∃ hα : ∀ j, 0 < α j,
      (∀ j, α j < 1) ∧ StrictAnti α ∧ Tendsto α atTop (𝓝 0) ∧
      ∀ j, Tendsto (fun n => (U (α j) (hα j) n).map (fun q i => compactClosedBallClass (r i) q))
        atTop (𝓝 (S.map (fun w i =>
          compactBallGHP (intermediateBrownianSphere R (α j) hR (hα j) w).toProper (r i)))) := by
  let X (w : LifetimeLabelPaths × I) := originalMeasuredSphereLimitAt 1 zero_lt_one w.1 w.2
  let q (i : ℕ) := r i / R / cWP.toNNReal
  have hq (i : ℕ) : 0 < q i := div_pos (div_pos (hr i) hR) (Real.toNNReal_pos.mpr actual_cWP_pos)
  obtain ⟨a,ha,hAnti,hlim,hGood⟩ := RadialClass.random_compact_good_scaled_radii_proved
    S.toMeasure X (measurable_originalMeasuredSphereLimitAt 1 zero_lt_one).aemeasurable q hq
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds zero_lt_one))
  let α (j : ℕ) := a (j + J)
  have hα (j : ℕ) : 0 < α j := ha (j + J)
  have hα1 (j : ℕ) : α j < 1 := hJ (j + J) (Nat.le_add_left J j)
  refine ⟨α,hα,hα1,hAnti.comp_strictMono
    (fun _ _ h => Nat.add_lt_add_right h J),(tendsto_add_atTop_iff_nat J).mpr hlim,?_⟩
  intro j
  let Y := intermediateBrownianSphere R (α j) hR (hα j)
  have hYGeo : ∀ᵐ w ∂S.toMeasure, RootGeodesic (Y w).toPointedMeasured := by
    filter_upwards [hGeo] with w hw
    exact rootGeodesic_scaleCompact (X w) _ _ _ hw
  have hYNull (i : ℕ) : ∀ᵐ w ∂S.toMeasure, NullRadialBoundary (Y w).toPointedMeasured (r i) := by
    filter_upwards [hGood (j + J) i] with w hw
    apply nullRadialBoundary_scaleCompact
    rw [intermediate_boundary_radius_eq R (α j) (r i) hR (hα j)]
    exact hw
  exact compact_closed_ball_joint_law_of_weak S Y
    (measurable_intermediateBrownianSphere R (α j) hR (hα j)) hYGeo r hr hYNull
    (U (α j) (hα j)) (hWeak (α j) (hα j) (hα1 j))

end WP.V5.Brownian
