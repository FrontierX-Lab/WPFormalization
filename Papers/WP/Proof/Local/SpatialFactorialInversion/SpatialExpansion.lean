import Papers.WP.Proof.Local.SpatialFactorialInversion.WindowTests
import Papers.WP.Proof.Local.SpatialBallObservables.Kernel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
universe v w
open Set MeasureTheory
open scoped NNReal BigOperators
namespace WP.V5.Local.SpatialInversion
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedBalls WP.V5.Local.Statements
open WP.V5.MeasuredGeometry WP.V5.Local.Joint WP.V5.Local.FactorialGroup
open WP.External WP.External.HyperbolicPacking

/-- Finite inversion on the SAME actual surface and its original area/angle
rooting, using the exact original WindowTuple tests. -/
theorem surface_ball_factorial_inversion (C : QuotientClassicalGeometry)
    (Γ : CofiniteSurfaceGroup) (N M : ℕ)
    (hM : ∀ G : SurfaceGroup, (primitiveConfigurationExact G (N : ℝ)).atoms.card≤M)
    (r : ℝ≥0) (hN : 4*(r : ℝ)≤(N : ℝ))
    (F : CompactGHP → ℝ) (hF : Measurable F) (hb : ∃ K : ℝ, ∀ b, |F b|≤K) :
    (∫ b, F b ∂surfaceBallLaw C Γ r)=
      (primitiveBallObservable C r F hF hb) emptyConfiguration+
      ∑ j ∈ Finset.Icc 1 M,(j.factorial : ℝ)⁻¹ *
        ∫ a, extendWindowTest (inversionWindowTest C r F hF hb N j) a
          ∂expectedFactorialMeasure (surfaceConfigurationLaw Γ (N : ℝ)) j := by
  let := surfaceConfigurationLaw_probability Γ (N : ℝ)
  rw [surface_ball_integral_eq_primitive_decoder C Γ r F hF N hN]
  change (∫ q, (primitiveBallObservable C r F hF hb) q
    ∂surfaceConfigurationLaw Γ (N : ℝ))=_
  rw [ExpectedProof.factorial_inversion (surfaceConfigurationLaw Γ (N : ℝ)) M
    (surfaceConfigurationLaw_cap Γ N M hM) (primitiveBallObservable C r F hF hb)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [forwardDifference_integral_eq_window C r F hF hb Γ N j]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
    {hcomplete : CompleteAmbient A}

/-- The original physical spatial average, not an abstract rooted statistic. -/
theorem source_spatial_factorial_inversion (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (N M : ℕ)
    (hM : ∀ Γ : SurfaceGroup, (primitiveConfigurationExact Γ (N : ℝ)).atoms.card≤M)
    (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
    (r : ℝ≥0) (hN : 4*(r : ℝ)≤(N : ℝ))
    (F : CompactGHP → ℝ) (hF : Measurable F) (hb : ∃ K : ℝ, ∀ b, |F b|≤K) :
    spatialAverage B C g n hs X r F=
      (primitiveBallObservable C r F hF hb) emptyConfiguration+
      ∑ j ∈ Finset.Icc 1 M,(j.factorial : ℝ)⁻¹ *
        ∫ a, extendWindowTest (inversionWindowTest C r F hF hb N j) a
          ∂expectedFactorialMeasure (surfaceConfigurationLaw (B.cofiniteGroup g n hs X) (N : ℝ)) j := by
  rw [SpatialBall.spatialAverage_eq_ball_integral B C g n hs X r F hF,
    sourceBallLaw_eq_surfaceBallLaw]
  exact surface_ball_factorial_inversion C (B.cofiniteGroup g n hs X) N M hM r hN F hF hb

/-- Radius fixes the finite window and finite inversion order BEFORE all
normal sources, genera/cusps, surfaces and bounded Borel observables. -/
theorem exists_uniform_source_spatial_factorial_inversion (r : ℝ≥0) :
    ∃ N M : ℕ, 4*(r : ℝ)≤(N : ℝ) ∧
      ∀ (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry)
        (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
        (F : CompactGHP → ℝ) (hF : Measurable F) (hb : ∃ K : ℝ, ∀ b, |F b|≤K),
      spatialAverage B C g n hs X r F=
        (primitiveBallObservable C r F hF hb) emptyConfiguration+
        ∑ j ∈ Finset.Icc 1 M,(j.factorial : ℝ)⁻¹ *
          ∫ a, extendWindowTest (inversionWindowTest C r F hF hb N j) a
            ∂expectedFactorialMeasure (surfaceConfigurationLaw (B.cofiniteGroup g n hs X) (N : ℝ)) j := by
  obtain ⟨N,hN⟩ := exists_nat_ge (4*(r : ℝ))
  obtain ⟨M,hM⟩ := exists_common_actual_primitive_cap N
  exact ⟨N,M,hN,fun B C g n hs X F hF hb =>
    source_spatial_factorial_inversion B C N M hM g n hs X r hN F hF hb⟩

end WP.V5.Local.SpatialInversion
