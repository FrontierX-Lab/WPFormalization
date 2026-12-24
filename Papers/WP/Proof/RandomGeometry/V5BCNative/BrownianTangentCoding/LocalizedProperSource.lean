import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.LocalizedSourceCoupling
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneProperLocus

/-! Use a full-probability Borel proper support without changing the raw
plane law or the probability of the original matched coding event. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Metric MeasureTheory Filter WP.V5.MeasuredGeometry
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding
open WP.V5.Local.Statements

/-- The exact measured tangent coupling is valid for a genuine raw plane
sample that is almost surely proper. The local success probability and
literal original path readout are preserved upon taking the proper subtype. -/
theorem natural_brownian_tangent_joint_balls_on_proper_support
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (finite : Ω → LifetimeLabelPaths) (plane : Ω → NonnegativePlanePaths)
    (hFinite : Measurable finite) (hPlane : Measurable plane)
    (hProper : ∀ᵐ ω ∂ P, properPlaneCode (plane ω))
    (r Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)) (A B : ℝ) (hA : 0 ≤ A) (hAB : A < B)
    (hB : B ≤ (Λ : ℝ)^4) (F : Set Ω) (ε : ℝ≥0∞) (hF : 1-ε ≤ P F) :
    let T := (Λ : ℝ)^4
    let hT : 0 < T := pow_pos hΛ 4
    let e (ω : Ω) := dilatedPath T ((Λ : ℝ)^2) (finite ω).1
    let z (ω : Ω) := dilatedPath T Λ (finite ω).2
    let X (ω : Ω) := (plane ω).1.val
    let Z (ω : Ω) := (plane ω).2
    (∀ ω ∈ F, (∀ u ∈ Icc 0 T, 0 ≤ e ω u) ∧ X ω 0 = 0 ∧
      (∀ u ∈ finiteEndWindows T A B, e ω u = X ω (tangentTime T A u)) ∧
      sInf (e ω '' Icc A B) = sInf (X ω '' (Iic (B-T) ∪ Ici A)) ∧
      (∀ u ∈ finiteEndWindows T A B, z ω u = Z ω (tangentTime T A u)) ∧
      CLGChainLocalization T hT.le r A B (e ω) (z ω) (X ω) (Z ω)) →
    ∃ read : Ω → NonnegativeProperPlanePaths, Measurable read ∧
      (∀ᵐ ω ∂ P, (read ω).val.val = (X ω,Z ω)) ∧
      ∃ Q : Measure (ProperGHP × ProperGHP), IsProbabilityMeasure Q ∧
        Q.map Prod.fst = P.map (fun ω => toProperGHP (scaledUnitSphere Λ hΛ (finite ω))) ∧
        Q.map Prod.snd = P.map (fun ω => toProperGHP (labelledPlane (read ω).val)) ∧
        ∀ (d : ℕ) (radii : Fin d → ℝ≥0), (∀ i, radii i ≤ r) →
          1-ε ≤ Q {xy | ∀ i, measuredBall xy.1 (radii i) = measuredBall xy.2 (radii i)} := by
  intro T hT e z X Z hEvent
  obtain ⟨read,hRead,hEq⟩ := proper_plane_readout_of_ae P plane hPlane hProper
  let F' : Set Ω := {ω | ω ∈ F ∧ (read ω).val.val = (X ω,Z ω)}
  have hF' : 1-ε ≤ P F' := by
    have he : F' =ᵐ[P] F := by
      filter_upwards [hEq] with ω hw
      apply propext
      simp [F',hw,X,Z]
    exact (measure_congr he).symm ▸ hF
  have hC := natural_brownian_tangent_proper_joint_balls_of_localization P (P.map finite) (P.map read)
    finite read hFinite hRead rfl rfl r Λ hΛ A B hA hAB hB F' ε hF'
  obtain ⟨Q,hQ,h₁,h₂,hBalls⟩ := hC (by
    intro ω hω
    have hω' : ω ∈ F ∧ (read ω).val.val = (X ω,Z ω) := hω
    have hX : (read ω).val.val.1 = X ω := congrArg Prod.fst hω'.2
    have hZ : (read ω).val.val.2 = Z ω := congrArg Prod.snd hω'.2
    simpa only [hX,hZ] using hEvent ω hω'.1)
  refine ⟨read,hRead,hEq,Q,hQ,?_,?_,hBalls⟩
  · rw [h₁,Measure.map_map (measurable_scaledUnitSphere_proper Λ hΛ) hFinite]
    rfl
  · rw [h₂,Measure.map_map measurable_nonnegative_labelledPlane_proper hRead]
    rfl

end WP.V5.Brownian.TangentCoding
