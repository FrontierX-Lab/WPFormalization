import Papers.WP.Proof.Local.FilledCoverLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledAreaDictionary

/-! The original native seed with its original root admits covers of arbitrarily
small energy at one fixed positive radius. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal UpperHalfPlane ENNReal Topology MatrixGroups Manifold ContDiff

universe u v w z

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot InfiniteAreaClassLaw WP.V5.Brownian.BC.Geometry
open WP.Probability.SpineClassicalProposal
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Spectral.ModifiedArea WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Spectral.ActualFilledNormal
open WP.External WP.External.HyperbolicPacking WP.V5.Stage1 WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.CuspDiskFamily
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A}

open WP.V5.Spectral.PlanarCutoffs

theorem native_ae_arbitrarily_small_covers :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (_Q : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (R : SupportedRealizations) (B : SourceBundle A hc)
        (hs : ∀ k : ℕ, WP.Stable 0 (k+3)) (W : ClassicalWPSource B)
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k)
          (W.typeData 0 (k+3) (hs k)) F)
        (T : MulticurveTopology.{u, v, w, z} G H) (_MI : MirzakhaniIntegration G H T)
        (_Slices : ClassicalBorderedSlices W) (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ξ ∂νB, ∀ t : Time, (Z ξ).val t = σ * BB ⟨t.val,t.property.1⟩ ξ) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ d ∂supportedSeedLaw S,
          HasArbitrarilySmallCovers δ (toProperGHP (nativeFilledPointed R d)) := by
  obtain ⟨σ,hσ,hConv⟩ := actual_wp_qstar_filled_old_root_ball_tv
    (G := G) (H := H) (A := A) (hc := hc)
  refine ⟨σ,hσ,?_⟩
  intro Q F R B hs W D T MI Slices S ΩB _ νB _ BB hBM Z hZ hScale
  have hEscape := actual_source_escape_of_any_positive_scale σ hσ halfType S ΩB νB BB hBM
    Z hZ hScale
  have hNative := (measurable_actual_filled_source_classes Q F R).2
  let _ := nativeFilledClassLaw_probability R S hEscape hNative
  obtain ⟨δ,hδ,hae⟩ := uniform_small_covers_of_tv W T MI Slices Q hs (nativeFilledClassLaw R S)
    (hConv Q F R B hs W D S ΩB νB BB hBM Z hZ hScale)
  exact ⟨δ,hδ,ae_of_ae_map hNative.aemeasurable hae⟩

end WP.V5.Brownian.BC.WPQStarClassCoupling
