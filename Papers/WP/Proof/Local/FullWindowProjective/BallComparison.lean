import Papers.WP.Proof.Local.FullWindowProjective.TVLimits
import Papers.WP.Proof.Local.BallBorel.MeasuredBall
import Papers.WP.Proof.Local.Targets.ClassicalQuotientBall
import Papers.WP.Proof.Local.BallBorel.Reconstruction
import Papers.WP.Proof.Local.SamplingFamily.PrimitiveConfiguration

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory
open scoped NNReal
namespace WP.V5.Local.WindowProjective
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.WindowGroup
open WP.V5.Local.WindowLaw WP.V5.Local.WindowSupport WP.V5.Local.BallBorel
open WP.V5.Local.Statements WP.V5.Local.Factorial.TVProof WP.V5.MeasuredGeometry
open WP.V5.Local.TupleIntegral WP.V5.Local.SamplingFamily

/-- The generated group need only contain the translations seen by this ball.
The conclusion preserves the whole ball, root and unnormalized physical area. -/
theorem full_window_generated_ball (C : QuotientClassicalGeometry) (Γ : SurfaceGroup)
    (N : ℕ) (r : ℝ≥0) (hr : 4*(r : ℝ) ≤ (N : ℝ)) :
    quotientBall C (generatedSurface ⟨actualFullWindow Γ N,actual_full_window_validGenerated Γ N⟩) r=
      quotientBall C Γ r := by
  apply quotientBall_eq_of_short_translations C
    (generatedSurface ⟨actualFullWindow Γ N,actual_full_window_validGenerated Γ N⟩)
    Γ (generated_full_window_le Γ N) r
  intro a ha hd
  exact Subgroup.subset_closure ((mem_actualFullWindow Γ N a).mpr ⟨ha,hd.trans hr⟩)

/-- A Borel event on the original counting configuration space, without a
choice of quotient representative or a nonmeasurable law fallback. -/
def fullWindowBallEvent (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (s : Set CompactGHP) : Set (Configuration PSL2) :=
  Subtype.val '' {q : GoodConfiguration | quotientBall C (generatedSurface q) r ∈ s}

theorem measurableSet_fullWindowBallEvent (C : QuotientClassicalGeometry) (r : ℝ≥0)
    {s : Set CompactGHP} (hs : MeasurableSet s) : MeasurableSet (fullWindowBallEvent C r s) := by
  let := WP.V5.Local.BallBorel.ClassicalTopology.secondCountableSubgroupState
  exact (MeasurableEmbedding.subtype_coe measurableSet_goodConfiguration).measurableSet_image'
    (hs.preimage ((measurable_quotientBall C r).comp measurable_generatedSurface))

theorem mem_fullWindowBallEvent_actual (C : QuotientClassicalGeometry) (Γ : SurfaceGroup)
    (N : ℕ) (r : ℝ≥0) (hr : 4*(r : ℝ) ≤ (N : ℝ)) (s : Set CompactGHP) :
    actualFullWindow Γ N ∈ fullWindowBallEvent C r s ↔ quotientBall C Γ r ∈ s := by
  constructor
  · rintro ⟨q,hq,hqΓ⟩
    have he : q=⟨actualFullWindow Γ N,actual_full_window_validGenerated Γ N⟩ := Subtype.ext hqΓ
    rw [he] at hq
    change quotientBall C (generatedSurface ⟨actualFullWindow Γ N,
      actual_full_window_validGenerated Γ N⟩) r ∈ s at hq
    rw [full_window_generated_ball C Γ N r hr] at hq
    exact hq
  · intro h
    refine ⟨⟨actualFullWindow Γ N,actual_full_window_validGenerated Γ N⟩,?_,rfl⟩
    change quotientBall C (generatedSurface ⟨actualFullWindow Γ N,
      actual_full_window_validGenerated Γ N⟩) r ∈ s
    rw [full_window_generated_ball C Γ N r hr]
    exact h

/-- The same Borel event recognizes the whole measured ball in the paper's
primitive configuration at exactly the original cutoff `4r+1`. -/
theorem mem_primitiveWindowBallEvent_actual (C : QuotientClassicalGeometry) (Γ : SurfaceGroup)
    (r : ℝ≥0) (s : Set CompactGHP) :
    primitiveConfigurationExact Γ (4*(r : ℝ)+1) ∈ fullWindowBallEvent C r s ↔
      quotientBall C Γ r ∈ s := by
  let hfin := finite_primitiveWindow Γ.val.group (4*(r : ℝ)+1)
  let Q := primitiveGoodConfiguration Γ (4*(r : ℝ)+1) hfin
  have hQ : Q.val = primitiveConfigurationExact Γ (4*(r : ℝ)+1) := rfl
  have hBall : quotientBall C (generatedSurface Q) r = quotientBall C Γ r :=
    quotientBall_primitive_generated C Γ r hfin
  rw [← hQ, ← hBall]
  constructor
  · rintro ⟨q,hq,heq⟩
    have he : q=Q := Subtype.ext heq
    exact he ▸ hq
  · intro h
    exact ⟨Q,h,rfl⟩

private theorem ball_law_tv_le_observation_tv (C : QuotientClassicalGeometry)
    (ρ σ : Measure SurfaceGroup) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (r : ℝ≥0) (observe : SurfaceGroup → Configuration PSL2) (hObserve : Measurable observe)
    (hBallEvent : ∀ Γ s, observe Γ ∈ fullWindowBallEvent C r s ↔ quotientBall C Γ r ∈ s) :
    totalVariationDistance (ρ.map (fun Γ => quotientBall C Γ r))
        (σ.map (fun Γ => quotientBall C Γ r)) ≤
      totalVariationDistance (ρ.map observe) (σ.map observe) := by
  apply totalVariationDistance_le
  intro s hs
  have he : (fun Γ => quotientBall C Γ r) ⁻¹' s = observe ⁻¹' fullWindowBallEvent C r s := by
    ext Γ
    exact (hBallEvent Γ s).symm
  rw [Measure.map_apply (measurable_quotientBall C r) hs,
    Measure.map_apply (measurable_quotientBall C r) hs, he]
  have hE := measurableSet_fullWindowBallEvent C r hs
  have hb := event_le_totalVariationDistance (ρ.map observe) (σ.map observe)
    (fullWindowBallEvent C r s) hE
  rw [Measure.map_apply hObserve hE, Measure.map_apply hObserve hE] at hb
  exact hb

/-- The ball law is controlled by the same actual full-window law. -/
theorem ball_law_tv_le_full_window_tv (C : QuotientClassicalGeometry)
    (ρ σ : Measure SurfaceGroup) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (N : ℕ) (r : ℝ≥0) (hr : 4*(r : ℝ) ≤ (N : ℝ)) :
    totalVariationDistance (ρ.map (fun Γ => quotientBall C Γ r))
        (σ.map (fun Γ => quotientBall C Γ r)) ≤
      totalVariationDistance (ρ.map (fun Γ => actualFullWindow Γ N))
        (σ.map (fun Γ => actualFullWindow Γ N)) :=
  ball_law_tv_le_observation_tv C ρ σ r (fun Γ => actualFullWindow Γ N)
    (measurable_actual_full_window N) (fun Γ => mem_fullWindowBallEvent_actual C Γ N r hr)

/-- Total variation contracts from the original primitive window to the
whole measured quotient ball on the same surface groups. -/
theorem ball_law_tv_le_primitive_window_tv (C : QuotientClassicalGeometry)
    (ρ σ : Measure SurfaceGroup) [IsFiniteMeasure ρ] [IsFiniteMeasure σ] (r : ℝ≥0) :
    totalVariationDistance (ρ.map (fun Γ => quotientBall C Γ r))
        (σ.map (fun Γ => quotientBall C Γ r)) ≤
      totalVariationDistance (ρ.map (fun Γ => primitiveConfigurationExact Γ (4*(r : ℝ)+1)))
        (σ.map (fun Γ => primitiveConfigurationExact Γ (4*(r : ℝ)+1))) :=
  ball_law_tv_le_observation_tv C ρ σ r
    (fun Γ => primitiveConfigurationExact Γ (4*(r : ℝ)+1))
    (measurable_primitiveConfigurationExact (4*(r : ℝ)+1))
    (fun Γ => mem_primitiveWindowBallEvent_actual C Γ r)

end WP.V5.Local.WindowProjective
