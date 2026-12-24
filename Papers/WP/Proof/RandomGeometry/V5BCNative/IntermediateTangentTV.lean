import Papers.WP.Proof.RandomGeometry.V5BCNative.IntermediateBrownianReroot
import Papers.WP.Proof.RandomGeometry.V5BCNative.IntermediateGoodWindows
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledBallTV

/-! Total variation of the actual compact Brownian intermediate and plane
balls from the matched measured CLG event on their shared sample. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory WP.V5.MeasuredGeometry
open scoped Topology NNReal ENNReal unitInterval

namespace WP.V5.Brownian

open MeasuredReroot TangentCoding AnalyticClosure
open WP.V5.Local.Statements WP.V5.Local.Factorial WP.V5.Local.QuotientClassBorel
open WP.V5.Brownian.BC.WPQStarClassCoupling

private theorem original_intermediate_tangent_observation_tv_of_measured_coupling
    {E : Type*} [MeasurableSpace E] (J : ProperGHP → E) (hJ : Measurable J)
    (μ : Measure LifetimeLabelPaths) [IsProbabilityMeasure μ]
    (ν : Measure NonnegativeProperPlanePaths)
    (R α : ℝ) (hR : 0 < R) (hα : 0 < α) (r ε : ℝ≥0)
    (hMatch : ∀ x y, measuredBall x r = measuredBall y r → J x = J y) :
    let P := (μ.prod (volume : Measure I)).prod contourMarkLaw
    let Λ := (R / α * cWP).toNNReal
    let hΛ : 0 < (Λ : ℝ) := Real.toNNReal_pos.mpr (mul_pos (div_pos hR hα) actual_cWP_pos)
    (∀ n, P.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
      empiricalUnitSphereAt w.1.1 0 w.2 n) =
        P.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
          empiricalUnitSphereAt w.1.1 w.1.2 w.2 n)) →
    ∀ Q : Measure (ProperGHP × ProperGHP), [IsProbabilityMeasure Q] →
      Q.map Prod.fst = μ.map (fun w => toProperGHP (scaledUnitSphere Λ hΛ w)) →
      Q.map Prod.snd = ν.map (fun w => toProperGHP (labelledPlane w.val)) →
      1 - (ε : ℝ≥0∞) ≤ Q {xy | measuredBall xy.1 r = measuredBall xy.2 r} →
      totalVariationDistance
        (((μ.prod (volume : Measure I)).map (fun w =>
          toProperGHP (intermediateBrownianSphere R α hR hα w).toProper)).map
            J)
        ((ν.map (fun w => toProperGHP (labelledPlane w.val))).map
          J) ≤ (ε : ℝ) := by
  intro P Λ hΛ hMarks Q hQ h₁ h₂ hGood
  let A : Set (ProperGHP × ProperGHP) := {xy | measuredBall xy.1 r = measuredBall xy.2 r}
  have hm : Measurable (fun q => measuredBall q r) := measurable_properClosedBall r
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  let _ : SecondCountableTopology CompactGHP := WP.V5.Local.DoubleSurface.compactGHP_secondCountable_proved
  have hA : MeasurableSet A := measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp measurable_snd)
  have hComp : Q Aᶜ ≤ (ε : ℝ≥0∞) := by
    rw [measure_compl hA (measure_ne_top _ _), measure_univ]
    exact tsub_le_iff_tsub_le.mpr hGood
  have hTV := map_tv_le_exception Q (hJ.comp measurable_fst) (hJ.comp measurable_snd) Aᶜ
    (ae_of_all _ (fun xy h => hMatch _ _ (by simpa [A] using h)))
  rw [← Measure.map_map hJ measurable_fst,← Measure.map_map hJ measurable_snd,h₁,h₂,
    ← intermediate_brownian_proper_law_of_original_mark_reroot μ R α hR hα hMarks] at hTV
  exact hTV.trans (ENNReal.toReal_mono ENNReal.coe_ne_top hComp)

/-- The exact intermediate area-rooted sphere and the original plane have
TV distance at most the failure of their common measured-ball event.
The uniform-area root is identified by the original finite mark laws. -/
theorem original_intermediate_tangent_ball_tv_of_measured_coupling
    (μ : Measure LifetimeLabelPaths) [IsProbabilityMeasure μ]
    (ν : Measure NonnegativeProperPlanePaths)
    (R α : ℝ) (hR : 0 < R) (hα : 0 < α) (r ε : ℝ≥0) :
    let P := (μ.prod (volume : Measure I)).prod contourMarkLaw
    let Λ := (R / α * cWP).toNNReal
    let hΛ : 0 < (Λ : ℝ) := Real.toNNReal_pos.mpr (mul_pos (div_pos hR hα) actual_cWP_pos)
    (∀ n, P.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
      empiricalUnitSphereAt w.1.1 0 w.2 n) =
        P.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
          empiricalUnitSphereAt w.1.1 w.1.2 w.2 n)) →
    ∀ Q : Measure (ProperGHP × ProperGHP), [IsProbabilityMeasure Q] →
      Q.map Prod.fst = μ.map (fun w => toProperGHP (scaledUnitSphere Λ hΛ w)) →
      Q.map Prod.snd = ν.map (fun w => toProperGHP (labelledPlane w.val)) →
      1 - (ε : ℝ≥0∞) ≤ Q {xy | measuredBall xy.1 r = measuredBall xy.2 r} →
      totalVariationDistance
        (((μ.prod (volume : Measure I)).map (fun w =>
          toProperGHP (intermediateBrownianSphere R α hR hα w).toProper)).map
            (fun q => measuredBall q r))
        ((ν.map (fun w => toProperGHP (labelledPlane w.val))).map
          (fun q => measuredBall q r)) ≤ (ε : ℝ) := by
  exact original_intermediate_tangent_observation_tv_of_measured_coupling
    (fun q => measuredBall q r) (measurable_properClosedBall r) μ ν R α hR hα r ε
    (fun _ _ h => h)

private theorem compactClosedBallClass_measuredBall
    (q : ProperGHP) (s r : ℝ≥0) (hsr : s ≤ r) :
    compactClosedBallClass s (measuredBall q r) = measuredBall q s := by
  refine Quot.inductionOn q ?_
  intro X
  change compactClosedBallClass s (measuredBall (toProperGHP X) r) =
    measuredBall (toProperGHP X) s
  rw [measuredBall_mk_proved, measuredBall_mk_proved]
  change compactClosedBallClass s (toCompactGHP (X.closedBall r)) = toCompactGHP (X.closedBall s)
  rw [compactClosedBallClass_mk]
  symm
  apply Quot.sound
  exact ProperTruncation.nested_closedBall_measured_isometry X.toPointedMeasured s r hsr

/-- All the smaller observation balls use a single largest-ball match.
The exact restricted area is retained at every coordinate. -/
theorem original_intermediate_tangent_joint_ball_tv_of_measured_coupling
    (μ : Measure LifetimeLabelPaths) [IsProbabilityMeasure μ]
    (ν : Measure NonnegativeProperPlanePaths)
    (R α : ℝ) (hR : 0 < R) (hα : 0 < α) (r ε : ℝ≥0)
    (radii : ℕ → ℝ≥0) (hRadii : ∀ i, radii i ≤ r) :
    let P := (μ.prod (volume : Measure I)).prod contourMarkLaw
    let Λ := (R / α * cWP).toNNReal
    let hΛ : 0 < (Λ : ℝ) := Real.toNNReal_pos.mpr (mul_pos (div_pos hR hα) actual_cWP_pos)
    (∀ n, P.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
      empiricalUnitSphereAt w.1.1 0 w.2 n) =
        P.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
          empiricalUnitSphereAt w.1.1 w.1.2 w.2 n)) →
    ∀ Q : Measure (ProperGHP × ProperGHP), [IsProbabilityMeasure Q] →
      Q.map Prod.fst = μ.map (fun w => toProperGHP (scaledUnitSphere Λ hΛ w)) →
      Q.map Prod.snd = ν.map (fun w => toProperGHP (labelledPlane w.val)) →
      1 - (ε : ℝ≥0∞) ≤ Q {xy | measuredBall xy.1 r = measuredBall xy.2 r} →
      totalVariationDistance
        (((μ.prod (volume : Measure I)).map (fun w =>
          toProperGHP (intermediateBrownianSphere R α hR hα w).toProper)).map
            (fun q i => measuredBall q (radii i)))
        ((ν.map (fun w => toProperGHP (labelledPlane w.val))).map
          (fun q i => measuredBall q (radii i))) ≤ (ε : ℝ) := by
  refine original_intermediate_tangent_observation_tv_of_measured_coupling
    (fun q i => measuredBall q (radii i)) (Measurable.of_eval fun i => measurable_properClosedBall (radii i))
    μ ν R α hR hα r ε ?_
  intro x y hXY
  funext i
  rw [← compactClosedBallClass_measuredBall x (radii i) r (hRadii i),
    ← compactClosedBallClass_measuredBall y (radii i) r (hRadii i),hXY]

end WP.V5.Brownian
