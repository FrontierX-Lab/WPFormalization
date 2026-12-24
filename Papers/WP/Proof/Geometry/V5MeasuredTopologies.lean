import Papers.WP.Proof.Geometry.CompactBallRestriction.Convergence
import Papers.WP.Proof.Geometry.CompactRadialMeasurability.ScaledRadii
import Papers.WP.Proof.Geometry.ProperMeasuredTruncation.Truncation
import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions
import Papers.WP.Proof.Geometry.Classical.MeasuredGHPPolish
import Papers.WP.Proof.Geometry.Classical.LocalizedRootedGP
import Papers.WP.Proof.Geometry.ProperSupportReconstruction.Combined

/-! Public compact/local measured-space theorem APIs. Original definitions and
instances are shared below the proof layer. Proper GHP/GP reconstruction and
metric laws are proved; unrelated deferred source obligations remain explicit. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal NNReal
namespace WP.V5.MeasuredGeometry





/-- Finite measures on compact metric spaces are Radon; no regularity of a
paper-specific law is an extra field. -/
theorem compact_measure_regular (X : CompactPointedMeasured) :
    Measure.Regular X.measure := by infer_instance

theorem proper_measure_regular (X : ProperPointedMeasured) :
    Measure.Regular X.measure := by infer_instance



















































/-- Source ADH compact metric characterization; proofs are pending. -/
theorem compact_distance_characterization (X Y : CompactPointedMeasured) :
    (compactGHP X.toPointedMeasured Y.toPointedMeasured = 0 ↔
      RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) ∧
    (compactGP X.toPointedMeasured Y.toPointedMeasured = 0 ↔
      RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured) ∧
    compactGP X.toPointedMeasured Y.toPointedMeasured ≤
      compactGHP X.toPointedMeasured Y.toPointedMeasured := by
  exact ⟨(Classical.compact_finite_rooted_ghp X Y X).2.2.2,
    (Classical.compact_finite_rooted_gp X Y X).2.2.2,
    CompactMeasuredComparison.compactGP_le_compactGHP X Y⟩

/-- Exact quotient representation bridges; definitions above do not use them. -/
theorem compact_quotient_bridges (X Y : CompactPointedMeasured) :
    (toCompactGHP X = toCompactGHP Y ↔
      RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) ∧
    (toCompactGP X = toCompactGP Y ↔
      RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured) ∧
    compactGHPDistance (toCompactGHP X) (toCompactGHP Y) =
      compactGHP X.toPointedMeasured Y.toPointedMeasured ∧
    compactGPDistance (toCompactGP X) (toCompactGP Y) =
      compactGP X.toPointedMeasured Y.toPointedMeasured := by
  exact ⟨CompactGHPQuotient.quotient_eq_iff X Y,
    CompactGPQuotient.quotient_eq_iff X Y,
    CompactGHPQuotient.representative_inf_eq X Y,
    CompactGPQuotient.representative_inf_eq X Y⟩

/-- Metric axioms are conclusions, rather than fields assumed by the model. -/
theorem compactGHP_metric_axioms :
    (∀ x y, 0 ≤ compactGHPDistance x y) ∧
    (∀ x y, compactGHPDistance x y = compactGHPDistance y x) ∧
    (∀ x y z, compactGHPDistance x z ≤ compactGHPDistance x y + compactGHPDistance y z) ∧
    (∀ x y, compactGHPDistance x y = 0 ↔ x = y) := by
  exact CompactGHPQuotient.metric_axioms

theorem compactGP_metric_axioms :
    (∀ x y, 0 ≤ compactGPDistance x y) ∧
    (∀ x y, compactGPDistance x y = compactGPDistance y x) ∧
    (∀ x y z, compactGPDistance x z ≤ compactGPDistance x y + compactGPDistance y z) ∧
    (∀ x y, compactGPDistance x y = 0 ↔ x = y) := by
  exact CompactGPQuotient.metric_axioms

/-- v5's proper/nonlength regularity argument, not an application of ADH's
length-space theorem. This is a paper-new statement with a temporary proof. -/
theorem proper_ball_cost_right_continuous (X Y : ProperPointedMeasured) (r : ℝ≥0) :
    ContinuousWithinAt (fun s : ℝ≥0 => compactGHP
      (closedBallSpace X.toPointedMeasured s) (closedBallSpace Y.toPointedMeasured s))
      (Ici r) r ∧
    ContinuousWithinAt (fun s : ℝ≥0 => compactGP
      (closedBallSpace X.toPointedMeasured s) (closedBallSpace Y.toPointedMeasured s))
      (Ici r) r := by
  exact ⟨ProperCosts.ball_ghp_right_continuous X Y r,
    ProperCosts.ball_gp_right_continuous X Y r⟩

/-- Integrability is stated explicitly; the Bochner integral definitions do not
silently count an unproved integrability assertion as a completed proof. -/
theorem proper_local_integrable (X Y : ProperPointedMeasured) :
    IntegrableOn (fun r : ℝ => Real.exp (-r) * min 1
      (compactGHP (closedBallSpace X.toPointedMeasured r.toNNReal)
        (closedBallSpace Y.toPointedMeasured r.toNNReal))) (Ioi 0) volume ∧
    IntegrableOn (fun r : ℝ => Real.exp (-r) * min 1
      (compactGP (closedBallSpace X.toPointedMeasured r.toNNReal)
        (closedBallSpace Y.toPointedMeasured r.toNNReal))) (Ioi 0) volume := by
  exact ⟨ProperCosts.ball_ghp_integrable X Y, ProperCosts.ball_gp_integrable X Y⟩

/-- The proper-space reconstruction and its exact support/root GP variant. -/
theorem proper_local_zero_iff (X Y : ProperPointedMeasured) :
    (localGHP X Y = 0 ↔ RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) ∧
    (localGP X Y = 0 ↔ RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured) := by
  exact WP.V5.MeasuredGeometry.ProperGPSupport.proper_local_zero_iff_proved X Y

/-- Closed-ball restriction at a positive radius requires an inward-approximable
limit, supplied here by geodesicity, and a null limiting sphere. Prelimits are
arbitrary compact spaces and need not be length spaces. -/
theorem compact_ball_restriction (Xn : ℕ → CompactPointedMeasured)
    (X : CompactPointedMeasured) (r : ℝ≥0) (hr : 0 < r)
    (hX : Geodesic X.toPointedMeasured)
    (hboundary : NullRadialBoundary X.toPointedMeasured r)
    (hconv : Tendsto (fun n => compactGHP (Xn n).toPointedMeasured X.toPointedMeasured)
      atTop (𝓝 0)) :
    Tendsto (fun n => compactGHP (closedBallSpace (Xn n).toPointedMeasured r)
      (closedBallSpace X.toPointedMeasured r)) atTop (𝓝 0) := by
  exact CompactBallRestriction.compact_ball_restriction_proved Xn X r hr hX hboundary hconv

/-- Almost every radius is enough for the integral distance. No continuity of
ball restriction at every radius is assumed for proper nonlength spaces. -/
theorem localGHP_of_ae_ball_convergence (Xn : ℕ → ProperPointedMeasured)
    (X : ProperPointedMeasured)
    (hballs : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun n => compactGHP
        (closedBallSpace (Xn n).toPointedMeasured r.toNNReal)
        (closedBallSpace X.toPointedMeasured r.toNNReal)) atTop (𝓝 0)) :
    Tendsto (fun n => localGHP (Xn n) X) atTop (𝓝 0) := by
  simpa only [localGHP] using ProperCosts.ball_ghp_integral_tendsto_zero Xn X hballs





/-- Borel radius costs for proper spaces, including the paper's nonlength domain. -/
theorem proper_ball_cost_measurable (X Y : ProperPointedMeasured) :
    Measurable (fun r : ℝ≥0 => compactGHP (closedBallSpace X.toPointedMeasured r)
      (closedBallSpace Y.toPointedMeasured r)) ∧
    Measurable (fun r : ℝ≥0 => compactGP (closedBallSpace X.toPointedMeasured r)
      (closedBallSpace Y.toPointedMeasured r)) := by
  exact ⟨ProperCosts.ball_ghp_measurable X Y, ProperCosts.ball_gp_measurable X Y⟩

/-- Almost-everywhere ball isometry reconstructs the entire proper space. -/
theorem proper_isometry_of_ae_balls (X Y : ProperPointedMeasured) :
    ((∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), RootedMeasuredIsometry
      (closedBallSpace X.toPointedMeasured r.toNNReal)
      (closedBallSpace Y.toPointedMeasured r.toNNReal)) →
      RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) ∧
    ((∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), RootedSupportIsometry
      (closedBallSpace X.toPointedMeasured r.toNNReal)
      (closedBallSpace Y.toPointedMeasured r.toNNReal)) →
      RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured) := by
  exact WP.V5.MeasuredGeometry.ProperGPSupport.proper_isometry_of_ae_balls_proved X Y

theorem localGP_of_ae_ball_convergence (Xn : ℕ → ProperPointedMeasured)
    (X : ProperPointedMeasured)
    (hballs : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun n => compactGP
        (closedBallSpace (Xn n).toPointedMeasured r.toNNReal)
        (closedBallSpace X.toPointedMeasured r.toNNReal)) atTop (𝓝 0)) :
    Tendsto (fun n => localGP (Xn n) X) atTop (𝓝 0) := by
  simpa only [localGP] using ProperCosts.ball_gp_integral_tendsto_zero Xn X hballs

/-- These equivalences and metric laws are paper-new on the full proper domain;
ADH's length-space Polish theorem is not invoked on nonlength spaces. -/
theorem proper_quotient_bridges (X Y : ProperPointedMeasured) :
    (toProperGHP X = toProperGHP Y ↔
      RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) ∧
    (toProperGP X = toProperGP Y ↔
      RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured) ∧
    localGHPDistance (toProperGHP X) (toProperGHP Y) = localGHP X Y ∧
    localGPDistance (toProperGP X) (toProperGP Y) = localGP X Y := by
  exact WP.V5.MeasuredGeometry.ProperGPSupport.proper_quotient_bridges_proved X Y

theorem localGHP_metric_axioms :
    (∀ x y, 0 ≤ localGHPDistance x y) ∧
    (∀ x y, localGHPDistance x y = localGHPDistance y x) ∧
    (∀ x y z, localGHPDistance x z ≤ localGHPDistance x y + localGHPDistance y z) ∧
    (∀ x y, localGHPDistance x y = 0 ↔ x = y) := by
  exact WP.V5.MeasuredGeometry.ProperGluing.localGHP_metric_axioms_proved

theorem localGP_metric_axioms :
    (∀ x y, 0 ≤ localGPDistance x y) ∧
    (∀ x y, localGPDistance x y = localGPDistance y x) ∧
    (∀ x y z, localGPDistance x z ≤ localGPDistance x y + localGPDistance y z) ∧
    (∀ x y, localGPDistance x y = 0 ↔ x = y) := by
  exact WP.V5.MeasuredGeometry.ProperGPSupport.localGP_metric_axioms_proved

/-- The exact truncation estimate for the actual ball. -/
theorem localGHP_ball_truncation (X : ProperPointedMeasured) (R : ℝ≥0) :
    localGHP X (X.closedBall R).toProper ≤ Real.exp (-(R : ℝ)) ∧
    ∀ G : ProperGHP → ℝ,
      (∀ x y, |G x - G y| ≤ localGHPDistance x y) →
      |G (toProperGHP X) - G (toProperGHP (X.closedBall R).toProper)| ≤
        Real.exp (-(R : ℝ)) := by
  exact ProperTruncation.localGHP_ball_truncation_proved X R

/-- Measurability is required of the actual random compact isometry class.
Fubini supplies deterministic radii, rather than a sample-dependent radius. -/
theorem random_compact_null_radial_boundaries {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → CompactPointedMeasured)
    (hX : AEMeasurable (fun ω => toCompactGHP (X ω)) P) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), ∀ᵐ ω ∂P,
      NullRadialBoundary (X ω).toPointedMeasured r.toNNReal := by
  exact RadialClass.random_compact_null_radial_boundaries_proved P X hX

/-- Countably many positive radial factors can be avoided jointly. The factors
include 1/c_WP and (R_i/R)/c_WP in the paper's application. -/
theorem random_compact_good_scaled_radii {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → CompactPointedMeasured)
    (hX : AEMeasurable (fun ω => toCompactGHP (X ω)) P)
    (q : ℕ → ℝ≥0) (hq : ∀ i, 0 < q i) :
    ∃ a : ℕ → ℝ≥0, (∀ n, 0 < a n) ∧ StrictAnti a ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ n i, ∀ᵐ ω ∂P,
        NullRadialBoundary (X ω).toPointedMeasured (a n * q i) := by
  exact RadialClass.random_compact_good_scaled_radii_proved P X hX q hq





/-- ADH's classical compact Polish theorem. -/
theorem compactGHP_polish : PolishSpace CompactGHP := by
  exact Classical.measured_ghp_polish.1

/-- ADH's local Polish theorem is stated only on its length-space domain. -/
theorem properLengthGHP_polish : PolishSpace ProperLengthGHP := by
  exact Classical.measured_ghp_polish.2

/-- ALW's localized GP convergence characterization on the present proper
subdomain. No GHP restriction-continuity claim at atoms is inferred. -/
theorem localGP_iff_null_sphere_ball_convergence (Xn : ℕ → ProperPointedMeasured)
    (X : ProperPointedMeasured) :
    Tendsto (fun n => localGP (Xn n) X) atTop (𝓝 0) ↔
    ∀ r : ℝ≥0, 0 < r → NullRadialBoundary X.toPointedMeasured r →
      Tendsto (fun n => compactGP
        (closedBallSpace (Xn n).toPointedMeasured r)
        (closedBallSpace X.toPointedMeasured r)) atTop (𝓝 0) := by
  exact Classical.localized_rooted_gp Xn X

end WP.V5.MeasuredGeometry
