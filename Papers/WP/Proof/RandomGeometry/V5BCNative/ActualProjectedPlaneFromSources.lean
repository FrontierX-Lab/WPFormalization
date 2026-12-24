import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualProjectedPlaneLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteBCContourAssembly

/-! The full infinite projected conclusion, directly from the two cited
classical geometries on their own literal finite and infinite sources. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal MatrixGroups UpperHalfPlane unitInterval

universe u v w
namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGluing RootPrefixGeometry WP.V5.Brownian.BC.Geometry
open PhysicalLabelCutoff FiniteWPAreaLaw InfiniteAreaClassLaw InfiniteGraftBorel
open QInfiniteRealization GraftRealizationProposal RootSourceAttachment
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper WP.V5.MeasuredGeometry.CompactGlobal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.V5.Local.WindowProjective WP.V5.Stage1
open WP.Probability.SpineClassicalProposal
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open WP.V5.MeasuredGeometry.CompactBallRestriction

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H} {hc : CompleteAmbient M}

/-- The original projected infinite Brownian plane limit on the same
strict finite WP source. The incoming finite data are the published BC
contour and nearest-leaf estimates on its genuine tree marginal, and
the tangent data are the published CLG local path estimates. -/
theorem actual_projected_plane_weak_of_BC_CLG_sources :
    ∃ spineScale : ℝ, 0 < spineScale ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = spineScale * BB ⟨t.val,t.property.1⟩ ω) →
        ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
        ∀ (μS : ProbabilityMeasure LifetimeLabelPaths) (μP : ProbabilityMeasure NonnegativeProperPlanePaths),
        let S₀ := μS.prod (⟨volume,inferInstance⟩ : ProbabilityMeasure I)
        let P₀ := S₀.toMeasure.prod contourMarkLaw
        (∀ᵐ w ∂S₀.toMeasure,
          RootGeodesic (originalMeasuredSphereLimitAt 1 zero_lt_one w.1 w.2).toPointedMeasured) →
        (∀ n, P₀.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
          empiricalUnitSphereAt w.1.1 0 w.2 n) =
            P₀.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
              empiricalUnitSphereAt w.1.1 w.1.2 w.2 n)) →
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
        ∃ (hLift : NativeSeedLiftExists A) (hProb : ∀ n, IsProbabilityMeasure
          (nativeScaledProjectedProperLawOfExistence A hLift S (L n)⁻¹
            (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal)),
        let law (n : ℕ) : ProbabilityMeasure ProperGHP :=
          ⟨nativeScaledProjectedProperLawOfExistence A hLift S (L n)⁻¹
            (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,hProb n⟩
        let planeLaw : ProbabilityMeasure ProperGHP := μP.map (fun w => toProperGHP (labelledPlane w.val))
        Tendsto law atTop (𝓝 planeLaw) := by
  obtain ⟨spineScale,hSpineScale,hCore⟩ :=
    actual_projected_plane_weak_of_finite_law_and_tangent_coupling
      (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨spineScale,hSpineScale,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hBB Z hZ hPath L hL hLim μS μP S₀ P₀
    hGeo hMarks hTangent ΩF _ PF _ tree hTree hTreeLaw hFiniteSource
  have hY13 := actual_finite_marked_Y13_of_contour_leaf_inputs F μS ΩF PF tree hTree
    hTreeLaw hFiniteSource
  obtain ⟨hProb, hWeak⟩ := hCore C F A B hs W D S ΩB νB BB hBB Z hZ hPath L hL hLim μS μP
    hGeo hMarks hTangent hY13
  exact ⟨native_seed_lifts_exist A, hProb, hWeak⟩

end WP.V5.Brownian.BC.WPQStarClassCoupling
