import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.NaturalVolume
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredTangentCoupling

/-! Consume the stochastic coding-window event on the actual finite and
two-sided quotient metrics. In particular the marginal measured spaces
are determined by the raw lifetime and label paths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

namespace WP.V5.Brownian.TangentCoding

open Set Metric MeasureTheory WP.V5.MeasuredGeometry
open scoped ENNReal NNReal

/-- Conditional on the Curien–Le Gall stochastic window event for the
original raw paths, there is a coupling of their actual measured balls.
The finite contour duration is `Λ⁴` and both source measures are their
literal Lebesgue pushforwards. -/
theorem natural_brownian_tangent_coupling_from_window_event
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Λ : ℝ) (r : ℝ≥0) (e z X Z : Ω → ℝ → ℝ)
    (hz : ∀ ω, Continuous (z ω)) (hZ : ∀ ω, Continuous (Z ω))
    (hEscape : ∀ ω (s : ℝ), Bornology.IsBounded (planeCodeProjection (X ω) (Z ω) ⁻¹'
      closedBall (planeCodeProjection (X ω) (Z ω) 0) s))
    (F : Set Ω) (ε : ℝ≥0∞) (hF : 1-ε ≤ P F) :
    let T := Λ^4
    let hT : 0≤T := by dsimp only [T]; positivity
    let p (ω : Ω) := realFiniteCodeProjection T hT (e ω) (z ω)
    let q (ω : Ω) := planeCodeProjection (X ω) (Z ω)
    let A (ω : Ω) := (finiteCodePointedMeasured T hT (e ω) (z ω) (hz ω)).toProper
    let B (ω : Ω) := planeCodePointedMeasured (X ω) (Z ω) (hZ ω) (hEscape ω)
    (∀ ω ∈ F, ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ T ∧
      (∀ t ∈ Icc 0 T, p ω t ∈ closedBall (p ω 0) (r:ℝ) → t ∈ Icc 0 a ∪ Icc b T) ∧
      (∀ t, q ω t ∈ closedBall (q ω 0) (r:ℝ) → t ∈ Icc 0 a ∪ Icc (b-T) 0) ∧
      (∀ t ∈ Icc 0 a ∪ Icc b T, p ω t ∈ closedBall (p ω 0) (r:ℝ) ↔
        q ω (tangentTime T a t) ∈ closedBall (q ω 0) (r:ℝ)) ∧
      (∀ v ∈ Icc 0 a ∪ Icc b T, ∀ w ∈ Icc 0 a ∪ Icc b T,
        p ω v ∈ closedBall (p ω 0) (r:ℝ) → p ω w ∈ closedBall (p ω 0) (r:ℝ) →
          dist (p ω v) (p ω w) = dist (q ω (tangentTime T a v)) (q ω (tangentTime T a w)))) →
    Measurable (fun ω => compactBallGHP (A ω) r) →
    Measurable (fun ω => compactBallGHP (B ω) r) →
    (∀ ω ∈ F, ∀ s : ℝ≥0, s ≤ r → RootedMeasuredIsometry
      (closedBallSpace (A ω).toPointedMeasured s) (closedBallSpace (B ω).toPointedMeasured s)) ∧
    ∃ Q : Measure (CompactGHP × CompactGHP), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = P.map (fun ω => compactBallGHP (A ω) r) ∧
      Q.map Prod.snd = P.map (fun ω => compactBallGHP (B ω) r) ∧
      1-ε ≤ Q {w | w.1=w.2} := by
  intro T hT p q A B hWindow hClassA hClassB
  have hIso (ω : Ω) (hω : ω ∈ F) : RootedMeasuredIsometry
      (closedBallSpace (A ω).toPointedMeasured r) (closedBallSpace (B ω).toPointedMeasured r) := by
    obtain ⟨a,b,ha,hab,hb,hFin,hInf,hMem,hDist⟩ := hWindow ω hω
    exact measured_tangent_rooted_balls_of_code_distances (A ω).toPointedMeasured (B ω).toPointedMeasured
      r (p ω) (q ω) (continuous_realFiniteCodeProjection T hT (e ω) (z ω) (hz ω)).measurable
      (continuous_planeCodeProjection (X ω) (Z ω) (hZ ω)).measurable
      T a b ha hab hb rfl rfl rfl rfl (realFiniteCodeProjection_onto T hT (e ω) (z ω))
      (planeCodeProjection_surjective (X ω) (Z ω)) hFin hInf hMem hDist
  exact measured_ball_classes_of_isometry_event P A B r F ε hF hIso hClassA hClassB

end WP.V5.Brownian.TangentCoding
