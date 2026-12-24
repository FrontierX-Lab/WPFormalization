import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualProjectedProperLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.ProjectedWindowTV
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.RawJointWindows
import Papers.WP.Proof.Local.FullWindowProjective.TVPushforward

/-! The original projected coupling window controls all smaller windows
of the actual rescaled entire proper carriers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
open Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGluing RootPrefixGeometry WP.V5.Brownian.BC.Geometry
open FiniteUniformRootMark FiniteMarkedBorel FiniteWPAreaLaw InfiniteAreaClassLaw InfiniteGraftBorel
open QInfiniteRealization GraftRealizationProposal RootSourceAttachment
open WP.V5.Local WP.V5.Local.Representation WP.V5.Spectral.ActualFilledNormal WP.V5.Stage1
open WP.V5.Local.Statements WP.V5.Local.SurfaceRooting WP.V5.Local.QuotientClassBorel
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper WP.V5.MeasuredGeometry.CompactGlobal
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Probability.SpineClassicalProposal

/-- The original finite projected law on the whole area-rooted carrier. -/
def finiteScaledProjectedProperLaw (F : ClassicalFiniteGeometrySource) (N : ℕ)
    (a : ℝ) (ha : 0 < a) (b : ℝ≥0) : Measure ProperGHP :=
  (strictMarkedLaw N).map (fun q => toProperGHP
    (scaleProper a ha b ((finiteProjectedReadout F).properSpace q)))

private theorem map_scaled_projected_ball_eq_map_larger {Ω I : Type*} [MeasurableSpace Ω]
    {G : Ω → SurfaceGroup} {l : ∀ w, SL2Lift (Deck (G w))} {root : Ω → ℍ}
    (D : ActualProjectedReadout G l root) (μ : Measure Ω)
    (a : ℝ) (ha : 0 < a) (b R : ℝ≥0)
    (ρ : I → ℝ≥0) (hρ : ∀ i, ρ i / a.toNNReal ≤ R) :
    let J (x : ProperGHP) (i : I) := measuredBall x (ρ i)
    let K (x : Unit → CompactGHP) := scaledRawWindow
      (fun i => ρ i / a.toNNReal) a ha b (compactToProperClass (x ()))
    ((μ.map (fun w => toProperGHP (scaleProper a ha b (D.properSpace w)))).map J) =
      ((μ.map (fun (w : Ω) (_ : Unit) => D.window R w)).map K) := by
  intro J K
  have hJ : Measurable J := Measurable.of_eval (fun i => measurable_properClosedBall (ρ i))
  have hK : Measurable K := (measurable_scaledRawWindow _ a ha b).comp
    (measurable_compactToProperClass.comp (measurable_pi_apply ()))
  have hW : Measurable (fun w : Ω => fun _ : Unit => D.window R w) :=
    Measurable.of_eval (fun _ => D.measurable_window R)
  rw [Measure.map_map hJ (D.measurable_scaled_properClass a ha b),Measure.map_map hK hW]
  congr 1
  funext w i
  change measuredBall (toProperGHP (scaleProper a ha b (D.properSpace w))) (ρ i) =
    compactGHPRescale a ha b (measuredBall (compactToProperClass (D.window R w)) (ρ i / a.toNNReal))
  rw [measuredBall_mk_proved,compactBallGHP_scaleProper,← D.window_eq_ball R w,
    ← measuredBall_mk_proved (D.properSpace w) R,
    raw_ball_read_from_larger _ _ (hρ i),
    measuredBall_mk_proved]

/-- One matched original projected window controls the actual rescaled
joint window laws. Mass is scaled after restriction, with no renormalization. -/
theorem actual_scaled_projected_joint_tv_le_larger
    (F : ClassicalFiniteGeometrySource) (N : ℕ) (hN : 0 < N)
    (A : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability, ∀ M : ℝ, ∃ k : ℕ, trajectoryLabel w.val k < M)
    (a : ℝ) (ha : 0 < a) (b R : ℝ≥0) {I : Type*}
    (ρ : I → ℝ≥0) (hρ : ∀ i, ρ i / a.toNNReal ≤ R) :
    totalVariationDistance
      ((finiteScaledProjectedProperLaw F N a ha b).map (fun x i => measuredBall x (ρ i)))
      ((nativeScaledProjectedProperLaw A S a ha b).map (fun x i => measuredBall x (ρ i))) ≤
    totalVariationDistance
      (finiteProjectedWindowLaw F N (fun _ : Unit => R))
      (nativeProjectedWindowLaw A S (fun _ : Unit => R)) := by
  let K (x : Unit → CompactGHP) := scaledRawWindow
    (fun i => ρ i / a.toNNReal) a ha b (compactToProperClass (x ()))
  have hK : Measurable K := (measurable_scaledRawWindow _ a ha b).comp
    (measurable_compactToProperClass.comp (measurable_pi_apply ()))
  let _ : IsProbabilityMeasure (finiteProjectedWindowLaw F N (fun _ : Unit => R)) :=
    finiteProjectedWindowLaw_probability F N hN _
  let _ : IsProbabilityMeasure (nativeProjectedWindowLaw A S (fun _ : Unit => R)) :=
    nativeProjectedWindowLaw_probability A S he _
  change totalVariationDistance
    (((strictMarkedLaw N).map (fun q => toProperGHP
      (scaleProper a ha b ((finiteProjectedReadout F).properSpace q)))).map
        (fun x i => measuredBall x (ρ i)))
    (((supportedSeedLaw S).map (fun w => toProperGHP
      (scaleProper a ha b ((nativeProjectedReadout A).properSpace w)))).map
        (fun x i => measuredBall x (ρ i))) ≤ _
  rw [map_scaled_projected_ball_eq_map_larger (finiteProjectedReadout F) _ a ha b R ρ hρ,
    map_scaled_projected_ball_eq_map_larger (nativeProjectedReadout A) _ a ha b R ρ hρ]
  exact WP.V5.Local.WindowProjective.event_tv_map_le
    (finiteProjectedWindowLaw F N (fun _ : Unit => R))
    (nativeProjectedWindowLaw A S (fun _ : Unit => R)) K hK

end WP.V5.Brownian.BC.WPQStarClassCoupling
