import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.WindowSuccess
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.JointTangentBalls

/-! The measured (Y.14) coupling consumes the original CLG path window
and the two localization formulas in Lemma 5. Lemma 6's two conclusions
are derived before pushing the original law to the measured spaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Metric MeasureTheory WP.V5.MeasuredGeometry
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding
open WP.V5.Local.Statements

/-- The two preimage supports and localized infimum formulas in [50,
Lemma 5, (10)–(11)] on the actual smaller and larger stopping windows.
Neither the simultaneous ball membership nor the matched distance is assumed. -/
def CLGChainLocalization (T : ℝ) (hT : 0 ≤ T) (r : ℝ≥0) (A B : ℝ) (e z X Z : ℝ → ℝ) : Prop :=
  let p := realFiniteCodeProjection T hT e z
  let q := planeCodeProjection X Z
  ∃ a b c d : ℝ, 0 ≤ a ∧ a ≤ c ∧ c ≤ A ∧ B ≤ d ∧ d ≤ b ∧ b ≤ T ∧
    (∀ t ∈ Icc 0 T, p t ∈ closedBall (p 0) (r : ℝ) → t ∈ finiteEndWindows T a b) ∧
    (∀ t, q t ∈ closedBall (q 0) (r : ℝ) → t ∈ planeEndWindows T a b) ∧
    (∀ s t : finiteEndWindows T c d, (s:ℝ) ∈ finiteEndWindows T a b →
      (t:ℝ) ∈ finiteEndWindows T a b → p s ∈ closedBall (p 0) (r:ℝ) →
      p t ∈ closedBall (p 0) (r:ℝ) →
        dist (p s) (p t) = (finiteWindowChainEDistance T c d e z s t).toReal) ∧
    (∀ s t : planeEndWindows T c d, (s:ℝ) ∈ planeEndWindows T a b →
      (t:ℝ) ∈ planeEndWindows T a b → q s ∈ closedBall (q 0) (r:ℝ) →
      q t ∈ closedBall (q 0) (r:ℝ) →
        dist (q s) (q t) = (planeWindowChainEDistance T c d X Z s t).toReal)

/-- The true finite and infinite measured classes on the same classical
code coupling. Only the original lifetime and label agreement, and the two
individual CLG chain localizations are required on its success event. -/
theorem natural_brownian_tangent_proper_joint_balls_of_localization
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μS : Measure LifetimeLabelPaths) (μP : Measure NonnegativeProperPlanePaths)
    (finite : Ω → LifetimeLabelPaths) (plane : Ω → NonnegativeProperPlanePaths)
    (hFinite : Measurable finite) (hPlane : Measurable plane)
    (hMargS : P.map finite = μS) (hMargP : P.map plane = μP)
    (r Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)) (A B : ℝ) (hA : 0 ≤ A) (hAB : A < B)
    (hB : B ≤ (Λ : ℝ)^4) (F : Set Ω) (ε : ℝ≥0∞) (hF : 1-ε ≤ P F) :
    let T := (Λ : ℝ)^4
    let hT : 0 < T := pow_pos hΛ 4
    let e (ω : Ω) := dilatedPath T ((Λ : ℝ)^2) (finite ω).1
    let z (ω : Ω) := dilatedPath T Λ (finite ω).2
    let X (ω : Ω) := (plane ω).val.val.1
    let Z (ω : Ω) := (plane ω).val.val.2
    (∀ ω ∈ F, (∀ u ∈ Icc 0 T, 0 ≤ e ω u) ∧ X ω 0 = 0 ∧
      (∀ u ∈ finiteEndWindows T A B, e ω u = X ω (tangentTime T A u)) ∧
      sInf (e ω '' Icc A B) = sInf (X ω '' (Iic (B-T) ∪ Ici A)) ∧
      (∀ u ∈ finiteEndWindows T A B, z ω u = Z ω (tangentTime T A u)) ∧
      CLGChainLocalization T hT.le r A B (e ω) (z ω) (X ω) (Z ω)) →
    ∃ Q : Measure (ProperGHP × ProperGHP), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = μS.map (fun w => toProperGHP (scaledUnitSphere Λ hΛ w)) ∧
      Q.map Prod.snd = μP.map (fun w => toProperGHP (labelledPlane w.val)) ∧
      ∀ (d : ℕ) (radii : Fin d → ℝ≥0), (∀ i, radii i ≤ r) →
        1-ε ≤ Q {xy | ∀ i, measuredBall xy.1 (radii i) = measuredBall xy.2 (radii i)} := by
  intro T hT e z X Z hEvent
  apply natural_brownian_tangent_proper_joint_balls P μS μP finite plane hFinite hPlane
    hMargS hMargP r Λ hΛ F ε hF
  intro ω hω
  obtain ⟨he,hX0,hLife,hMiddle,hLabel,hLocal⟩ := hEvent ω hω
  obtain ⟨a,b,c,d,ha0,hac,hc,hd,hdb,hb,hsFinite,hsPlane,hlFinite,hlPlane⟩ := hLocal
  have hX : ∀ u, 0 ≤ X ω u := (plane ω).property
  have hMatch := measured_tangent_window_match_of_localized_chains hA hAB hB hc hd
    (ha0.trans hac) (hdb.trans hb) hac hdb ha0 r (e ω) (z ω) (X ω) (Z ω)
    he hX hX0 hLife hMiddle hLabel hlFinite hlPlane
  refine ⟨a,b,ha0,hac.trans_lt (hc.trans_lt (hAB.trans_le (hd.trans hdb))),hb,
    hsFinite,hsPlane,hMatch.1,hMatch.2⟩

end WP.V5.Brownian.TangentCoding
