import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledWeak
import Papers.WP.Proof.Geometry.ActualFilledNormal.FilledPolygonExact

/-! The actual old-point distance theorem supplies joint measurability
and the original filled WP/BC convergence without a polygon premise. -/

noncomputable section
set_option autoImplicit false
universe u v w
open MeasureTheory ProbabilityTheory Set Filter
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology BoundedContinuousFunction

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open FiniteMarkedBorel InfiniteAreaClassLaw WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Statements WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.MeasuredGeometry
open Common VertexRoot StarFactor RootPrefixGeometry QInfiniteRealization FiniteWPAreaLaw
open WP.Probability.SpineClassicalProposal WP.V5.Local.Factorial
open WP.V5.Spectral.ActualFilledNormal
open WP.External WP.External.HyperbolicPacking

/-- The original finite and infinite marked filled classes are Borel maps
on their actual source spaces. -/
theorem measurable_actual_filled_source_classes (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (R : SupportedRealizations) :
    Measurable (fun q : StrictMarkedCode => toProperGHP (finiteMarkedFilledPointed F q)) ∧
      Measurable (fun d : SupportedSeed => toProperGHP (nativeFilledPointed R d)) :=
  measurable_actual_filled_source_classes_of_polygon_reverse C F R
    (TopologicalSpace.denseSeq ℍ)
    (fun Γ l z w => groupCountablePolygonCost_le_intrinsicEDist Γ l _
      (TopologicalSpace.denseRange_denseSeq ℍ) z w)

variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : WP.External.HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H}
  {hcomplete : CompleteAmbient M}

/-- The actual original filled WP/BC fixed-radius convergence in total variation. -/
theorem actual_wp_qstar_filled_ball_tv :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (_C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hcomplete)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*BB ⟨t.val,t.property.1⟩ ω) →
          ∀ R : ℝ≥0, Tendsto (fun k : ℕ => totalVariationDistance
            ((finiteFilledClassLaw F (k+1)).map (fun x => measuredBall x R))
            ((nativeFilledClassLaw A S).map (fun x => measuredBall x R))) atTop (𝓝 0) :=
  actual_wp_qstar_filled_ball_tv_of_polygon_reverse (G := G) (H := H) (M := M)
    (hcomplete := hcomplete) (TopologicalSpace.denseSeq ℍ)
    (fun Γ l z w => groupCountablePolygonCost_le_intrinsicEDist Γ l _
      (TopologicalSpace.denseRange_denseSeq ℍ) z w)

/-- The actual original filled WP/BC weak limit at the old-area marks. -/
theorem actual_wp_qstar_filled_old_mark_weak :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (_C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hcomplete)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*BB ⟨t.val,t.property.1⟩ ω) →
          ∀ f : ProperGHP →ᵇ ℝ,
            Tendsto (fun k : ℕ => ∫ x, f x ∂(finiteFilledClassLaw F (k+1))) atTop
              (𝓝 (∫ x, f x ∂(nativeFilledClassLaw A S))) :=
  actual_wp_qstar_filled_old_mark_weak_of_polygon_reverse (G := G) (H := H) (M := M)
    (hcomplete := hcomplete) (TopologicalSpace.denseSeq ℍ)
    (fun Γ l z w => groupCountablePolygonCost_le_intrinsicEDist Γ l _
      (TopologicalSpace.denseRange_denseSeq ℍ) z w)

end WP.V5.Brownian.BC.WPQStarClassCoupling
