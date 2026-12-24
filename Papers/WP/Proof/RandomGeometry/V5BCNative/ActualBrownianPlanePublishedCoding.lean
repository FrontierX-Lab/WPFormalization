import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBrownianPlaneCanonicalBoth
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteGridFromPublishedCoding
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourRawCodingLimit

/-! The original WP mesoscopic limits on the common canonical Brownian
plane. The inputs are BC's raw contour theorem and Le Gall's fixed-time
rerooting. -/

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

/-- All four original local limits of Theorem 21.1 on one canonical plane. -/
theorem actual_Theorem21_1_of_BC24_and_canonical_snakes
    (hEscape : ClassicalRadialWienerEscapes)
    (hDensity : ClassicalCLGLifetimeTripletDensity hEscape)
    (hReroot : OriginalFiniteContourReroot normalizedFiniteSnakeLaw.toMeasure)
    (hMinimum : PublishedBrownianMinimumDistanceLaw)
    (hInterior : ∀ᵐ e ∂normalizedExcursionRadialBridgeLaw.toMeasure,
      (∀ x ∈ Ioo (0:I) 1, 0 < e x) ∧
      (∀ i j : I, i ∈ Ioo (0:I) 1 → j ∈ Ioo (0:I) 1 → i ≠ j →
        IsLocalMin (fun t : I => e t) i → IsLocalMin (fun t : I => e t) j → e i ≠ e j))
    (hBC24 :
      let _ : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
      let E (w : LifetimeLabelPaths) := originalBCContourHeightScale • w.1
      let Z (w : LifetimeLabelPaths) := (2*cWP) • w.2
      Tendsto (fun n : ℕ => (strictFiniteBCTreeProbability (n+1) (Nat.succ_pos n)).map
        (actualRawCodingObservation (n+1))) atTop
          (𝓝 (normalizedFiniteSnakeLaw.map (originalRawCodingLimit E Z)))) :
    ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
      (A : SupportedRealizations) (B : SourceBundle M hc)
      (U : ClassicalWPSource B)
      (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
      (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k)
        (U.typeData 0 ((k+1)+2) (hs k)) F)
      (hRelabel : WP.V5.CuspOpening.ClassicalWPPhysicalCuspRelabeling U),
      let W (k : ℕ) := U.typeData 0 ((k+1)+2) (hs k)
      let μP := originalCLGPlaneLaw hEscape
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
  intro C F A B U hs D hRelabel W μP
  have hMatrices := originalFiniteRerootMatrices_of_contour_reroot
    normalizedFiniteSnakeLaw.toMeasure hReroot
  have hBC := bcFiniteCoupledLeafGridSources_of_published_coding_weak U hRelabel hs D hMinimum hInterior
    (actual_bc24_observation_weak_of_raw normalizedFiniteSnakeLaw hBC24)
  exact actual_Theorem21_1_of_canonical_Brownian_snakes hEscape hDensity
    C F A B hs W D hMatrices hBC

/-- Both original area-profile limits and their logarithmic exponents. -/
theorem actual_Corollary21_2_of_BC24_and_canonical_snakes
    (hEscape : ClassicalRadialWienerEscapes)
    (hDensity : ClassicalCLGLifetimeTripletDensity hEscape)
    (hReroot : OriginalFiniteContourReroot normalizedFiniteSnakeLaw.toMeasure)
    (hMinimum : PublishedBrownianMinimumDistanceLaw)
    (hInterior : ∀ᵐ e ∂normalizedExcursionRadialBridgeLaw.toMeasure,
      (∀ x ∈ Ioo (0:I) 1, 0 < e x) ∧
      (∀ i j : I, i ∈ Ioo (0:I) 1 → j ∈ Ioo (0:I) 1 → i ≠ j →
        IsLocalMin (fun t : I => e t) i → IsLocalMin (fun t : I => e t) j → e i ≠ e j))
    (hBC24 :
      let _ : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
      let E (w : LifetimeLabelPaths) := originalBCContourHeightScale • w.1
      let Z (w : LifetimeLabelPaths) := (2*cWP) • w.2
      Tendsto (fun n : ℕ => (strictFiniteBCTreeProbability (n+1) (Nat.succ_pos n)).map
        (actualRawCodingObservation (n+1))) atTop
          (𝓝 (normalizedFiniteSnakeLaw.map (originalRawCodingLimit E Z)))) :
    ∀ (_C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
      (A : SupportedRealizations) (B : SourceBundle M hc)
      (U : ClassicalWPSource B)
      (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
      (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k)
        (U.typeData 0 ((k+1)+2) (hs k)) F)
      (_hRelabel : WP.V5.CuspOpening.ClassicalWPPhysicalCuspRelabeling U),
      let μP := originalCLGPlaneLaw hEscape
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
        ∀ (L : ℕ → ℝ) (_hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
          Tendsto (fun n => L n / Real.sqrt (Real.sqrt ((n+2 : ℕ) : ℝ))) atTop (𝓝 0) →
          Tendsto (fun n => (finite n).map (fun q => finiteRootedAreaProfile F q (L n)))
            atTop (𝓝 limit) ∧
          ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (finite n).toMeasure
            {q | ε ≤ |Real.log (finiteRootedBallArea F q (L n)).toReal / Real.log (L n) - 4|})
              atTop (𝓝 0) := by
  intro C F A B U hs D hRelabel μP hAC
  let W (k : ℕ) := U.typeData 0 ((k+1)+2) (hs k)
  have hMatrices := originalFiniteRerootMatrices_of_contour_reroot
    normalizedFiniteSnakeLaw.toMeasure hReroot
  have hBC := bcFiniteCoupledLeafGridSources_of_published_coding_weak U hRelabel hs D hMinimum hInterior
    (actual_bc24_observation_weak_of_raw normalizedFiniteSnakeLaw hBC24)
  exact actual_Corollary21_2_of_canonical_Brownian_snakes hEscape hDensity
    C F A B hs W D hMatrices hBC hAC

end WP.V5.Brownian.BC.WPQStarClassCoupling
