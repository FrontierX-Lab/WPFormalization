import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredTangentCodeDistances
import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions
import Papers.WP.Proof.RandomGeometry.V5BCNative.SmoothNativeBalls.ClosedRestriction

/-! The original good event for the Curien–Le Gall coding coupling gives
one coupling of the exact measured ball laws, whose same good event applies
simultaneously to all smaller radii. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

namespace WP.V5.Brownian

open Set MeasureTheory WP.V5.MeasuredGeometry
open scoped ENNReal NNReal

/-- Push forward an original same-space good event to the exact compact
ball laws. The ball readout uses the actual restricted measures. -/
theorem measured_ball_classes_of_isometry_event
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ProperPointedMeasured) (r : ℝ≥0)
    (F : Set Ω) (ε : ℝ≥0∞) (hF : 1-ε ≤ P F)
    (hIso : ∀ ω ∈ F, RootedMeasuredIsometry
      (closedBallSpace (X ω).toPointedMeasured r) (closedBallSpace (Y ω).toPointedMeasured r))
    (hClassX : Measurable (fun ω => compactBallGHP (X ω) r))
    (hClassY : Measurable (fun ω => compactBallGHP (Y ω) r)) :
    (∀ ω ∈ F, ∀ s : ℝ≥0, s ≤ r →
      RootedMeasuredIsometry
        (closedBallSpace (X ω).toPointedMeasured s) (closedBallSpace (Y ω).toPointedMeasured s)) ∧
    ∃ Q : Measure (CompactGHP × CompactGHP), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = P.map (fun ω => compactBallGHP (X ω) r) ∧
      Q.map Prod.snd = P.map (fun ω => compactBallGHP (Y ω) r) ∧
      1-ε ≤ Q {z | z.1=z.2} := by
  constructor
  · intro ω hω s hs
    obtain ⟨e,he,hm⟩ := hIso ω hω
    obtain ⟨e',he',hm',_⟩ := BC.SmoothNativeBalls.larger_ball_restrict_same_isometry
      (X ω).toPointedMeasured (Y ω).toPointedMeasured s r hs e he hm
    exact ⟨e',he',hm'⟩
  · let code (ω : Ω) := (compactBallGHP (X ω) r,compactBallGHP (Y ω) r)
    have hCode : Measurable code := hClassX.prodMk hClassY
    refine ⟨P.map code,(Measure.isProbabilityMeasure_map_iff hCode.aemeasurable).mpr inferInstance, ?_, ?_,?_⟩
    · rw [Measure.map_map measurable_fst hCode]
      rfl
    · rw [Measure.map_map measurable_snd hCode]
      rfl
    · have hsF : F ⊆ code ⁻¹' {z | z.1=z.2} := by
        intro ω hω
        change compactBallGHP (X ω) r = compactBallGHP (Y ω) r
        exact Quot.sound (hIso ω hω)
      exact hF.trans ((measure_mono hsF).trans (Measure.le_map_apply hCode.aemeasurable _))


/-- The measured conclusion of (Y.14) on the very sample space and good
event of the classical coupling. The laws in the conclusion are the ball
readouts of the two supplied codes with their exact natural volumes.
No additional coupling or mass law is assumed. -/
theorem measured_tangent_coupling_of_source_code_event
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ProperPointedMeasured) (r Λ : ℝ≥0) (hΛ : 0 < (Λ:ℝ))
    (p : ∀ ω, ℝ → X ω) (q : ∀ ω, ℝ → Y ω)
    (hp : ∀ ω, Measurable (p ω)) (hq : ∀ ω, Measurable (q ω))
    (hVolX : ∀ ω, (X ω).measure = ((volume : Measure ℝ).restrict (Icc 0 1)).map (p ω))
    (hVolY : ∀ ω, (Y ω).measure = (volume : Measure ℝ).map (q ω))
    (hRootX : ∀ ω, p ω 0 = (X ω).root) (hRootY : ∀ ω, q ω 0 = (Y ω).root)
    (hSurjX : ∀ ω (x : X ω), ∃ t ∈ Icc 0 1, p ω t = x)
    (hSurjY : ∀ ω, Function.Surjective (q ω))
    (F : Set Ω) (ε : ℝ≥0∞) (hF : 1-ε ≤ P F)
    (hWindow : ∀ ω ∈ F, ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ (Λ:ℝ)^4 ∧
      (∀ t ∈ Icc 0 ((Λ:ℝ)^4),
        p ω (t/(Λ:ℝ)^4) ∈ Metric.closedBall (X ω).root ((r:ℝ)/(Λ:ℝ)) →
          t ∈ Icc 0 a ∪ Icc b ((Λ:ℝ)^4)) ∧
      (∀ t, q ω t ∈ Metric.closedBall (Y ω).root (r:ℝ) →
        t ∈ Icc 0 a ∪ Icc (b-(Λ:ℝ)^4) 0) ∧
      (∀ t ∈ Icc 0 a ∪ Icc b ((Λ:ℝ)^4),
        p ω (t/(Λ:ℝ)^4) ∈ Metric.closedBall (X ω).root ((r:ℝ)/(Λ:ℝ)) ↔
          q ω (tangentTime ((Λ:ℝ)^4) a t) ∈ Metric.closedBall (Y ω).root (r:ℝ)) ∧
      (∀ s ∈ Icc 0 a ∪ Icc b ((Λ:ℝ)^4), ∀ t ∈ Icc 0 a ∪ Icc b ((Λ:ℝ)^4),
        p ω (s/(Λ:ℝ)^4) ∈ Metric.closedBall (X ω).root ((r:ℝ)/(Λ:ℝ)) →
        p ω (t/(Λ:ℝ)^4) ∈ Metric.closedBall (X ω).root ((r:ℝ)/(Λ:ℝ)) →
          (Λ:ℝ)*dist (p ω (s/(Λ:ℝ)^4)) (p ω (t/(Λ:ℝ)^4)) =
            dist (q ω (tangentTime ((Λ:ℝ)^4) a s)) (q ω (tangentTime ((Λ:ℝ)^4) a t))))
    (hClassX : Measurable (fun ω => compactBallGHP (scaleProper Λ hΛ (Λ^4) (X ω)) r))
    (hClassY : Measurable (fun ω => compactBallGHP (Y ω) r)) :
    (∀ ω ∈ F, ∀ s : ℝ≥0, s ≤ r →
      RootedMeasuredIsometry
        (closedBallSpace (scaleProper Λ hΛ (Λ^4) (X ω)).toPointedMeasured s)
        (closedBallSpace (Y ω).toPointedMeasured s)) ∧
    ∃ Q : Measure (CompactGHP × CompactGHP), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = P.map (fun ω => compactBallGHP (scaleProper Λ hΛ (Λ^4) (X ω)) r) ∧
      Q.map Prod.snd = P.map (fun ω => compactBallGHP (Y ω) r) ∧
      1-ε ≤ Q {z | z.1=z.2} := by
  let L (ω : Ω) := scaleProper Λ hΛ (Λ^4) (X ω)
  have hIso (ω : Ω) (hω : ω ∈ F) :
      RootedMeasuredIsometry (closedBallSpace (L ω).toPointedMeasured r)
        (closedBallSpace (Y ω).toPointedMeasured r) := by
    obtain ⟨a,b,ha,hab,hb,hFin,hInf,hBall,hDist⟩ := hWindow ω hω
    exact measured_tangent_rooted_balls_at_original_scale (X ω) (Y ω) r Λ hΛ
      (p ω) (q ω) (hp ω) (hq ω) a b ha hab hb (hVolX ω) (hVolY ω)
      (hRootX ω) (hRootY ω) (hSurjX ω) (hSurjY ω) hFin hInf hBall hDist
  exact measured_ball_classes_of_isometry_event P L Y r F ε hF hIso hClassX hClassY

end WP.V5.Brownian
