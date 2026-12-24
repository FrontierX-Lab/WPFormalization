import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledParabolicSupport
import Papers.WP.Proof.Geometry.ActualModifiedArea.PointedRootNPS

/-! The original new-area NPS argument produces parabolic support for
the actual old-area BC limit from explicit ordinary geometric inputs. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal UpperHalfPlane ENNReal Topology

universe u v w z

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot InfiniteAreaClassLaw WP.V5.Brownian.BC.Geometry
open WP.Probability.SpineClassicalProposal
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.ModifiedArea WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.External WP.External.HyperbolicPacking

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A}

/-- The compactness and deterministic limit inputs use the actual
smooth filled spheres, while the old mark is the original BC area mark. -/
theorem actual_wp_qstar_native_parabolic_support_of_nps
    (hCompactness : UniformClosedSurfaceGHPCompactnessTarget)
    (hNPS : ∀ K : ℝ, 0 < K → NPSUniformSphereGHPTargetAtBound K) :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (_Q : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (R : SupportedRealizations) (B : SourceBundle A hc)
        (hs : ∀ k : ℕ, WP.Stable 0 (k+3)) (W : ClassicalWPSource B)
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k)
          (W.typeData 0 (k+3) (hs k)) F)
        (T : MulticurveTopology.{u,v,w,z} G H) (_MI : MirzakhaniIntegration G H T)
        (_Slices : ClassicalBorderedSlices W) (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = σ * BB ⟨t.val,t.property.1⟩ ω) →
        (∀ (n : ℕ) (hn : WP.Stable 0 n) (X : G.Moduli 0 n (fun _ => 0)),
          let C := (W.typeData 0 n hn).sourceCusps X
          let := C.discrete
          let := C.free
          Nonempty (WP.Topology.StandardOrientable.PairModel (FilledWPSphere W hn X) ∅ 0 0)) →
        (∀ μ : ProbabilityMeasure ProperGHP,
          NullMeasurableSet {c : ProperGHP | ¬ ParabolicClass c} (μ : Measure ProperGHP)) →
        ∀ᵐ c ∂nativeFilledClassLaw R S, ParabolicClass c := by
  obtain ⟨σ,hσ,hTransfer⟩ := actual_wp_qstar_native_parabolic_support_of_deterministic_filled_limits
    (G := G) (H := H) (A := A) (hc := hc)
  refine ⟨σ,hσ,?_⟩
  intro Q F R B hs W D T MI Slices S ΩB _ νB _ BB hBM Z hZ hScale hSphere hEvent
  obtain ⟨J,hJ,hIn⟩ := actual_wp_filled_spheres_in_compact_measured_class hCompactness W hs
  exact hTransfer Q F R B hs W D T MI Slices S ΩB νB BB hBM Z hZ hScale J hJ hIn hEvent
    (actual_wp_deterministic_filled_limit_parabolic W hNPS hSphere hs)

end WP.V5.Brownian.BC.WPQStarClassCoupling
