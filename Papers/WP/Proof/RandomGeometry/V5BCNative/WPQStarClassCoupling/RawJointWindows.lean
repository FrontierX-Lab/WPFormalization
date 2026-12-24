import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.BallTV
import Papers.WP.Proof.Geometry.MeasuredScaling.CompactTransfer
import Papers.WP.Proof.Geometry.ProperMeasuredTruncation.NestedBalls
import Papers.WP.Proof.Geometry.CompactProperContinuity.Functor

/-! One actual finite–infinite coupling controls the joint compact
window at all prescribed radii inside the original matched ball.
All raw metric and area scalings are applied after that same observation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal UpperHalfPlane MatrixGroups

universe u v w

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot RootPrefixGluing RootPrefixGeometry
open InfiniteAreaClassLaw WP.Probability.SpineClassicalProposal WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.MeasuredGeometry
open WP.V5.Local.QuotientClassBorel WP.V5.Local.AreaRootedClasses
open WP.V5.MeasuredGeometry.CompactGlobal WP.V5.MeasuredGeometry.ProperTruncation WP.V5.MeasuredGeometry.CompactProper
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource

/-- Restricting a measured ball twice gives the same compact class as the
original single restriction, with the original ambient metric and raw mass. -/
theorem raw_ball_read_from_larger (r R : ℝ≥0) (hr : r ≤ R) (x : ProperGHP) :
    measuredBall (compactToProperClass (measuredBall x R)) r = measuredBall x r := by
  obtain ⟨X,rfl⟩ := Quot.exists_rep x
  change measuredBall (compactToProperClass (measuredBall (toProperGHP X) R)) r =
    measuredBall (toProperGHP X) r
  rw [measuredBall_mk_proved,measuredBall_mk_proved]
  change measuredBall (toProperGHP (X.closedBall R).toProper) r = toCompactGHP (X.closedBall r)
  rw [measuredBall_mk_proved]
  symm
  exact Quot.sound (nested_closedBall_measured_isometry X.toPointedMeasured r R hr)

/-- The joint raw-ball readout permits deterministic distance and mass
scalings on each coordinate and does not renormalize a restricted measure. -/
def scaledRawWindow {I : Type*} (r : I → ℝ≥0) (a : ℝ) (ha : 0 < a) (b : ℝ≥0)
    (x : ProperGHP) : I → CompactGHP :=
  fun i => compactGHPRescale a ha b (measuredBall x (r i))

theorem measurable_scaledRawWindow {I : Type*} (r : I → ℝ≥0) (a : ℝ) (ha : 0 < a) (b : ℝ≥0) :
    Measurable (scaledRawWindow r a ha b) := by
  let _ : MetricSpace CompactGHP := compactClassMetric
  apply Measurable.of_eval
  intro i
  exact (compact_ghp_rescale_lipschitz a ha b).continuous.measurable.comp (measurable_properClosedBall (r i))

/-- The raw area laws of any joint family of smaller balls obey the
same coupling failure upper bound as the largest physical observation. -/
theorem measured_scaledRawWindow_tv_le_class_coupling_failure
    (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (S : SupportedRealizations) (R : ℝ≥0)
    (Q : Measure CodeJoined) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure (classCoupling C F S Q)] (E : Set CodeJoined) (hE : MeasurableSet E)
    (hg : ∀ᵐ p ∂Q, p ∉ E → ActualClassSmoothSuccess C F S R p)
    {I : Type*} (r : I → ℝ≥0) (hr : ∀ i, r i ≤ R) (a : ℝ) (ha : 0 < a) (b : ℝ≥0) :
    totalVariationDistance
      (((classCoupling C F S Q).map Prod.fst).map (scaledRawWindow r a ha b))
      (((classCoupling C F S Q).map Prod.snd).map (scaledRawWindow r a ha b)) ≤ Q.real E := by
  let f := scaledRawWindow r a ha b ∘ compactToProperClass
  have hf : Measurable f :=
    (measurable_scaledRawWindow r a ha b).comp measurable_compactToProperClass
  have hBall : Measurable (fun x : ProperGHP => measuredBall x R) := measurable_properClosedBall R
  have hComp : f ∘ (fun x => measuredBall x R) = scaledRawWindow r a ha b := by
    funext x i
    change compactGHPRescale a ha b (measuredBall (compactToProperClass (measuredBall x R)) (r i)) = _
    rw [raw_ball_read_from_larger (r i) R (hr i) x]
    rfl
  let μ := (classCoupling C F S Q).map Prod.fst
  let ν := (classCoupling C F S Q).map Prod.snd
  change totalVariationDistance (μ.map (scaledRawWindow r a ha b)) (ν.map (scaledRawWindow r a ha b)) ≤ _
  have hMap (m : Measure ProperGHP) :
      (m.map (fun x => measuredBall x R)).map f = m.map (scaledRawWindow r a ha b) := by
    rw [Measure.map_map hf hBall,hComp]
  rw [← hMap μ,← hMap ν]
  apply totalVariationDistance_le
  intro U hU
  rw [Measure.map_apply hf hU,Measure.map_apply hf hU]
  have h := event_le_totalVariationDistance (μ.map (fun x => measuredBall x R)) (ν.map (fun x => measuredBall x R))
    (f ⁻¹' U) (hU.preimage hf)
  exact h.trans (measured_ball_tv_le_class_coupling_failure C F S R Q E hE hg)

variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : WP.External.HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H}
  {hc : CompleteAmbient M}

/-- For every growing subscale window, the actual finite WP and native
q-star raw area laws match jointly on the same observations. A window
can include the whole finite list of radii used for the Brownian-plane
observations, with the same physical scalings in both marginals. -/
theorem actual_wp_qstar_growing_raw_joint_window_tv :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (S : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (A : ClassicalSpineSource halfType) (R : ℕ → ℝ≥0),
        Tendsto (fun k : ℕ => (R k : ℝ) / Real.sqrt (Real.sqrt ((k+2:ℕ):ℝ))) atTop (𝓝 0) →
        ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
          (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
          ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = σ * BB ⟨t.val,t.property.1⟩ ω) →
          ∀ (I : Type) (r : ℕ → I → ℝ≥0), (∀ k i, r k i ≤ R k) →
          ∀ (a : ℕ → ℝ) (ha : ∀ k, 0 < a k) (b : ℕ → ℝ≥0),
          Tendsto (fun k => totalVariationDistance
            ((wpGHPLaw C B 0 ((k+1)+2) (hs k)).map (scaledRawWindow (r k) (a k) (ha k) (b k)))
            ((infiniteClassLaw S A).map (scaledRawWindow (r k) (a k) (ha k) (b k)))) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,hCouple⟩ := actual_wp_q_star_subscale_couplings (G := G) (H := H) (M := M)
    (hcomplete := hc)
  refine ⟨σ,hσ,?_⟩
  intro C F S B hs W D A R hScale ΩB _ νB _ BB hB Z hZ hZScale I r hr a ha b
  obtain ⟨Q,E,_,hQ,hE,hZero,hGood⟩ := hCouple C F S B hs W D A R hScale ΩB νB BB hB Z hZ hZScale
  let (k : ℕ) : IsProbabilityMeasure (wpGHPLaw C B 0 ((k+1)+2) (hs k)) := by
    rw [← (hQ k).2.2.1]
    let _ : IsProbabilityMeasure (classCoupling C F S (Q k)) := (hQ k).2.1
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (infiniteClassLaw S A) := by
    rw [← (hQ 0).2.2.2]
    let _ : IsProbabilityMeasure (classCoupling C F S (Q 0)) := (hQ 0).2.1
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  apply squeeze_zero' (Eventually.of_forall (fun _ => totalVariationDistance_nonneg _ _)) ?_ hZero
  filter_upwards [hGood] with k hk
  let _ : IsProbabilityMeasure (Q k) := (hQ k).1.1
  let _ : IsProbabilityMeasure (classCoupling C F S (Q k)) := (hQ k).2.1
  have h := measured_scaledRawWindow_tv_le_class_coupling_failure C F S (R k)
    (Q k) (E k) (hE k) hk (r k) (hr k) (a k) (ha k) (b k)
  rw [(hQ k).2.2.1,(hQ k).2.2.2] at h
  exact h

end WP.V5.Brownian.BC.WPQStarClassCoupling
