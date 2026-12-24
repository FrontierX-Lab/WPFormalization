import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBrownianPlaneCanonical
import Papers.WP.Proof.Probability.StandardWiener

/-! The actual strict BC spine limits using the constructed standard Wiener process. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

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

open WP.Probability.Wiener

/-- Theorem 21.1 with the standard Wiener process constructed on its Gaussian law. -/
theorem actual_Theorem21_1_on_canonical_spine_with_Wiener_law :
    ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
      (A : SupportedRealizations) (B : SourceBundle M hc)
      (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
      (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
      (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F),
      ∀ (μS : ProbabilityMeasure LifetimeLabelPaths) (μP : ProbabilityMeasure NonnegativeProperPlanePaths),
      OriginalFiniteRerootMatrices μS.toMeasure →
      (∀ (r : ℝ≥0) (hr : 0 < r) (ε : ℝ≥0), 0 < ε →
        ∃ τ : ℝ≥0, 0 < τ ∧ ∀ α : ℝ≥0, ∀ hα : 0 < α, α < τ →
          let tangentScale := ((r : ℝ) / α * cWP).toNNReal
          let hTangentScale : 0 < (tangentScale : ℝ) := Real.toNNReal_pos.mpr
            (mul_pos (div_pos (by exact_mod_cast hr) hα) actual_cWP_pos)
          CLGLocalizedPathPair μS.toMeasure μP.toMeasure r tangentScale hTangentScale ε) →
      ∀ (ΩF : ℕ → Type) [∀ n, MeasurableSpace (ΩF n)]
        (PF : ∀ n, Measure (ΩF n)) [∀ n, IsProbabilityMeasure (PF n)]
        (tree : ∀ n, ΩF n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n)),
      (∀ n > 0, (PF n).map (tree n) = strictFiniteBCTreeLaw n) →
      StrictFiniteBCContourLeafInputs F μS ΩF PF tree hTree →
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
  obtain ⟨_, _, h⟩ := actual_Theorem21_1_on_canonical_spine_source (G := G) (H := H) (M := M) (hc := hc)
  intro C F A B hs W D
  exact h C F A B hs W D (C(ℝ≥0, ℝ)) standardWienerPathLaw.toMeasure (fun t ω => ω t)
    coordinate_isBrownian_standardWienerPathLaw

/-- Corollary 21.2 with the standard Wiener process constructed on its Gaussian law. -/
theorem actual_Corollary21_2_on_canonical_spine_with_Wiener_law :
    ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
      (A : SupportedRealizations) (B : SourceBundle M hc)
      (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
      (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
      (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F),
      ∀ (μS : ProbabilityMeasure LifetimeLabelPaths) (μP : ProbabilityMeasure NonnegativeProperPlanePaths),
      OriginalFiniteRerootMatrices μS.toMeasure →
      (∀ (r : ℝ≥0) (hr : 0 < r) (ε : ℝ≥0), 0 < ε →
        ∃ τ : ℝ≥0, 0 < τ ∧ ∀ α : ℝ≥0, ∀ hα : 0 < α, α < τ →
          let tangentScale := ((r : ℝ) / α * cWP).toNNReal
          let hTangentScale : 0 < (tangentScale : ℝ) := Real.toNNReal_pos.mpr
            (mul_pos (div_pos (by exact_mod_cast hr) hα) actual_cWP_pos)
          CLGLocalizedPathPair μS.toMeasure μP.toMeasure r tangentScale hTangentScale ε) →
      ∀ (ΩF : ℕ → Type) [∀ n, MeasurableSpace (ΩF n)]
        (PF : ∀ n, Measure (ΩF n)) [∀ n, IsProbabilityMeasure (PF n)]
        (tree : ∀ n, ΩF n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n)),
      (∀ n > 0, (PF n).map (tree n) = strictFiniteBCTreeLaw n) →
      StrictFiniteBCContourLeafInputs F μS ΩF PF tree hTree →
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
  obtain ⟨_, _, h⟩ := actual_Corollary21_2_on_canonical_spine_source (G := G) (H := H) (M := M) (hc := hc)
  intro C F A B hs W D
  exact h C F A B hs W D (C(ℝ≥0, ℝ)) standardWienerPathLaw.toMeasure (fun t ω => ω t)
    coordinate_isBrownian_standardWienerPathLaw

end WP.V5.Brownian.BC.WPQStarClassCoupling
