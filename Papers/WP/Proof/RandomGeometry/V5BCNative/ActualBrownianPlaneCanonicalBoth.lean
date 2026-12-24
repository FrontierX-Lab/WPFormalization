import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBrownianPlaneNormalizedFiniteSnake
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualCLGCanonicalTangent

/-! Use the same actual finite and proper plane laws in the Section 21 limits. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal unitInterval

universe u v w

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGeometry InfiniteAreaClassLaw WP.V5.Brownian.BC.Geometry
open PhysicalLabelCutoff FiniteWPAreaLaw InfiniteGraftBorel FiniteMarkedBorel FiniteUniformRootMark
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper WP.V5.MeasuredGeometry.CompactGlobal
open WP.V5.Local WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel WP.V5.Local.AreaRootedClasses
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.External WP.External.HyperbolicPacking
open WP.Probability.SpineClassicalProposal
open WP.V5.Brownian WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding
open WP.V5.Brownian.MeasuredReroot
open WP.V5.Brownian.Classical.ConditionalTransport WP.V5.Task2.CriticalMoving.Joint

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H} {hc : CompleteAmbient M}

open WP.Probability.Wiener WP.V5.Brownian.BC.OriginalSourceFCLT

theorem actual_Theorem21_1_of_canonical_Brownian_snakes
    (hEscape : ClassicalRadialWienerEscapes)
    (hDensity : ClassicalCLGLifetimeTripletDensity hEscape) :
    ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
      (A : SupportedRealizations) (B : SourceBundle M hc)
      (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
      (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
      (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F),
      let μP := originalCLGPlaneLaw hEscape
      OriginalFiniteRerootMatrices normalizedFiniteSnakeLaw.toMeasure →
      BCFiniteCoupledLeafGridSources F normalizedFiniteSnakeLaw →
      let S := canonicalSpineSource halfType
      ∃ (hLift : NativeSeedLiftExists A)
        (hProjected : ∀ L : Ioi (0:ℝ), IsProbabilityMeasure
          (nativeScaledProjectedProperLawOfExistence A hLift S (L:ℝ)⁻¹ (inv_pos.mpr L.property)
            ((vWP*(L:ℝ)^4)⁻¹).toNNReal))
        (hRaw : ∀ L : Ioi (0:ℝ), IsProbabilityMeasure
          (nativeScaledRawProperLaw A S (L:ℝ)⁻¹ (inv_pos.mpr L.property)
            ((vWP*(L:ℝ)^4)⁻¹).toNNReal)),
      let projectedInfinite (L : Ioi (0:ℝ)) : ProbabilityMeasure ProperGHP :=
        ⟨nativeScaledProjectedProperLawOfExistence A hLift S (L:ℝ)⁻¹ (inv_pos.mpr L.property)
          ((vWP*(L:ℝ)^4)⁻¹).toNNReal,hProjected L⟩
      let rawInfinite (L : Ioi (0:ℝ)) : ProbabilityMeasure ProperGP :=
        ⟨nativeScaledRawProperLaw A S (L:ℝ)⁻¹ (inv_pos.mpr L.property)
          ((vWP*(L:ℝ)^4)⁻¹).toNNReal,hRaw L⟩
      let planeGHP : ProbabilityMeasure ProperGHP := μP.map (fun w => toProperGHP (labelledPlane w.val))
      let planeGP : ProbabilityMeasure ProperGP := μP.map (fun w => toProperGP (labelledPlane w.val))
      Tendsto projectedInfinite atTop (𝓝 planeGHP) ∧ Tendsto rawInfinite atTop (𝓝 planeGP) ∧
        (∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
          Tendsto (fun n => L n / Real.sqrt (Real.sqrt ((n+2 : ℕ) : ℝ))) atTop (𝓝 0) →
          let projectedFinite (n : ℕ) : ProbabilityMeasure ProperGHP :=
            ⟨finiteScaledProjectedProperLaw F (n+1) (L n)⁻¹
              (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,
              finiteScaledProjectedProperLaw_probability F (n+1) (by omega) _ _ _⟩
          let rawFinite (n : ℕ) : ProbabilityMeasure ProperGP :=
            ⟨finiteScaledRawProperLaw C B (n+1) (hs n) (L n)⁻¹
              (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,
              finiteScaledRawProperLaw_probability C F B (n+1) (by omega) (hs n) (W n) (D n) _ _ _⟩
          Tendsto projectedFinite atTop (𝓝 planeGHP) ∧ Tendsto rawFinite atTop (𝓝 planeGP)) := by
  intro C F A B hs W D μP hMatrices hBC
  exact actual_Theorem21_1_of_normalized_finite_snake
    C F A B hs W D μP hMatrices (actual_CLG_canonical_intermediate_scale hEscape hDensity) hBC

theorem actual_Corollary21_2_of_canonical_Brownian_snakes
    (hEscape : ClassicalRadialWienerEscapes)
    (hDensity : ClassicalCLGLifetimeTripletDensity hEscape) :
    ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
      (A : SupportedRealizations) (B : SourceBundle M hc)
      (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
      (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
      (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F),
      let μP := originalCLGPlaneLaw hEscape
      OriginalFiniteRerootMatrices normalizedFiniteSnakeLaw.toMeasure →
      BCFiniteCoupledLeafGridSources F normalizedFiniteSnakeLaw →
      (∀ᵐ w ∂μP.toMeasure, PlaneRadialAbsoluteContinuity w) →
      let S := canonicalSpineSource halfType
      ∃ (hLift : NativeSeedLiftExists A)
        (profile : NonnegativeProperPlanePaths → C(ℝ≥0,ℝ)) (_hProfile : Measurable profile)
        (hNative : IsProbabilityMeasure (supportedSeedLaw S))
        (hFinite : ∀ n : ℕ, IsProbabilityMeasure (strictMarkedLaw (n+1))),
        (∀ᵐ w ∂μP.toMeasure, ∀ r : ℝ≥0, profile w r = (planeClosedBallArea w r).toReal) ∧
        let native : ProbabilityMeasure SupportedSeed := ⟨supportedSeedLaw S,hNative⟩
        let finite (n : ℕ) : ProbabilityMeasure StrictMarkedCode := ⟨strictMarkedLaw (n+1),hFinite n⟩
        let limit := μP.map profile
        Tendsto (fun L : Ioi (0:ℝ) => native.map (fun d => nativeRootedAreaProfileOfExistence A hLift d L))
          atTop (𝓝 limit) ∧
        (∀ ε : ℝ, 0 < ε → Tendsto (fun L : Ioi (0:ℝ) => native.toMeasure
          {d | ε ≤ |Real.log (nativeRootedBallAreaOfExistence A hLift d L).toReal / Real.log (L:ℝ) - 4|})
            atTop (𝓝 0)) ∧
        ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
          Tendsto (fun n => L n / Real.sqrt (Real.sqrt ((n+2 : ℕ) : ℝ))) atTop (𝓝 0) →
          Tendsto (fun n => (finite n).map (fun q => finiteRootedAreaProfile F q (L n)))
            atTop (𝓝 limit) ∧
          ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (finite n).toMeasure
            {q | ε ≤ |Real.log (finiteRootedBallArea F q (L n)).toReal / Real.log (L n) - 4|})
              atTop (𝓝 0) := by
  intro C F A B hs W D μP hMatrices hBC hAC
  exact actual_Corollary21_2_of_normalized_finite_snake
    C F A B hs W D μP hMatrices (actual_CLG_canonical_intermediate_scale hEscape hDensity) hBC hAC

end WP.V5.Brownian.BC.WPQStarClassCoupling
