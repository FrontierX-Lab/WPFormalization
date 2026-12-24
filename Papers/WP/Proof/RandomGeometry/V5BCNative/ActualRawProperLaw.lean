import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualProjectedProperLaw
import Papers.WP.Proof.Geometry.ProperGHPForgetGP

/-! Rescale the original untrimmed rooted class laws, with the entire area.
The class map uses the same proper carrier and the exact inverse radius. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
open Set Metric Filter MeasureTheory WP.V5.MeasuredGeometry
open scoped Topology NNReal ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.MeasuredGeometry

open CompactProper CompactGlobal WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel

/-- The metric and mass units on an original whole class are well defined
with the original root and every point of the ambient surface. -/
def properGHPRescale (a : ℝ) (ha : 0 < a) (b : ℝ≥0) : ProperGHP → ProperGHP :=
  Quot.lift (fun X => toProperGHP (scaleProper a ha b X)) (fun X Y h => by
    obtain ⟨e,hroot,hMeasure⟩ := h
    apply Quot.sound
    let U := scaleProper a ha b X
    let V := scaleProper a ha b Y
    have hIso : @Isometry U V U.metric.toEMetricSpace.toPseudoEMetricSpace
        V.metric.toEMetricSpace.toPseudoEMetricSpace (fun x => e x) := by
      apply @Isometry.of_dist_eq U V U.metric.toPseudoMetricSpace V.metric.toPseudoMetricSpace
      intro x y
      change a * @dist Y Y.metric.toDist (e x) (e y) = a * @dist X X.metric.toDist x y
      rw [e.isometry.dist_eq]
    refine ⟨⟨e.toEquiv,hIso⟩,hroot,?_⟩
    change Measure.map e ((b : ℝ≥0∞) • X.measure) = (b : ℝ≥0∞) • Y.measure
    rw [Measure.map_smul _ e.isometry.continuous.measurable.aemeasurable,hMeasure])

theorem properGHPRescale_mk (X : ProperPointedMeasured) (a : ℝ) (ha : 0 < a) (b : ℝ≥0) :
    properGHPRescale a ha b (toProperGHP X) = toProperGHP (scaleProper a ha b X) := rfl

/-- The original ambient measured balls of a scaled whole class are
the exact compact scalings of the original physical balls. -/
theorem measuredBall_properGHPRescale (a : ℝ) (ha : 0 < a) (b r : ℝ≥0) (x : ProperGHP) :
    measuredBall (properGHPRescale a ha b x) r =
      compactGHPRescale a ha b (measuredBall x (r / a.toNNReal)) := by
  obtain ⟨X,rfl⟩ := Quot.exists_rep x
  change measuredBall (properGHPRescale a ha b (toProperGHP X)) r =
    compactGHPRescale a ha b (measuredBall (toProperGHP X) (r / a.toNNReal))
  rw [properGHPRescale_mk,measuredBall_mk_proved,measuredBall_mk_proved]
  exact compactBallGHP_scaleProper X a ha b r

theorem measurable_properGHPRescale (a : ℝ) (ha : 0 < a) (b : ℝ≥0) :
    Measurable (properGHPRescale a ha b) := by
  let _ : MetricSpace CompactGHP := compactClassMetric
  have h := WP.V5.Brownian.TangentCoding.measurable_proper_of_ball_classes
    (fun x : ProperGHP => scaleProper a ha b (Quot.out x)) (fun n => by
      have he (x : ProperGHP) : compactBallGHP (scaleProper a ha b (Quot.out x)) (n : ℝ≥0) =
          compactGHPRescale a ha b (measuredBall x ((n : ℝ≥0) / a.toNNReal)) := by
        have hout : toProperGHP (Quot.out x) = x := Quot.out_eq x
        rw [←measuredBall_mk_proved,←properGHPRescale_mk,hout,measuredBall_properGHPRescale]
      simp_rw [he]
      exact (compact_ghp_rescale_lipschitz a ha b).continuous.measurable.comp (measurable_properClosedBall _))
  have he (x : ProperGHP) : toProperGHP (scaleProper a ha b (Quot.out x)) = properGHPRescale a ha b x := by
    have hout : toProperGHP (Quot.out x) = x := Quot.out_eq x
    rw [← properGHPRescale_mk,hout]
  simpa only [he] using h

end WP.V5.MeasuredGeometry

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGluing RootPrefixGeometry
open InfiniteAreaClassLaw
open WP.Probability.SpineClassicalProposal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel

/-- The literal native whole untrimmed original hyperbolic surface law.
The metric and the uncut area are rescaled before forgetting Hausdorff distance. -/
def nativeScaledRawProperLaw (A : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (a : ℝ) (ha : 0 < a) (b : ℝ≥0) : Measure ProperGP :=
  (infiniteClassLaw A S).map (properGHPToGP ∘ properGHPRescale a ha b)

theorem nativeScaledRawProperLaw_probability (C : QuotientClassicalGeometry)
    (A : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability, ∀ M : ℝ, ∃ k : ℕ, trajectoryLabel w.val k < M)
    (a : ℝ) (ha : 0 < a) (b : ℝ≥0) : IsProbabilityMeasure (nativeScaledRawProperLaw A S a ha b) := by
  let _ := infiniteClassLaw_probability C A S he
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_properGHPToGP.measurable.comp (measurable_properGHPRescale a ha b)).aemeasurable).mpr inferInstance

end WP.V5.Brownian.BC.WPQStarClassCoupling
