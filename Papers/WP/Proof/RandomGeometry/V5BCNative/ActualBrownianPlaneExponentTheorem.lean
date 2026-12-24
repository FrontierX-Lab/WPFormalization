import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBrownianPlaneProfileTheorem
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRadialExponent

/-! The logarithmic conclusions of Corollary 21.2 on both actual WP laws,
obtained from the original raw GP laws of Theorem 21.1. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal MatrixGroups UpperHalfPlane unitInterval ProbabilityTheory

universe u v w
namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGluing RootPrefixGeometry WP.V5.Brownian.BC.Geometry
open FiniteMarkedBorel FiniteUniformRootMark
open PhysicalLabelCutoff FiniteWPAreaLaw InfiniteAreaClassLaw InfiniteGraftBorel
open QInfiniteRealization GraftRealizationProposal RootSourceAttachment
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper WP.V5.MeasuredGeometry.CompactGlobal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel
open WP.V5.Local.AreaRootedClasses
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.V5.Local.WindowProjective WP.V5.Stage1
open WP.Probability.SpineClassicalProposal
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open WP.V5.MeasuredGeometry.CompactBallRestriction

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H} {hc : CompleteAmbient M}

local instance (A : SupportedRealizations) (d : SupportedSeed) :
    DiscreteTopology (seedNativeLift A d).group :=
  CoherentLift.lift_discrete (Deck (seedNativeGroup A d)) (seedNativeLift A d)

local instance (A : SupportedRealizations) (d : SupportedSeed) :
    IsCancelSMul (seedNativeLift A d).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck (seedNativeGroup A d)) (seedNativeGroup A d).property.2
  exact CoherentLift.lift_free (Deck (seedNativeGroup A d)) (seedNativeLift A d)

local instance (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    DiscreteTopology (finiteMarkedLift F q).group :=
  CoherentLift.lift_discrete (Deck (markedGroup F q)) (finiteMarkedLift F q)

local instance (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    IsCancelSMul (finiteMarkedLift F q).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck (markedGroup F q)) (markedGroup F q).property.2
  exact CoherentLift.lift_free (Deck (markedGroup F q)) (finiteMarkedLift F q)


open WP.Geometry.HyperbolicModel.OrbitSurface (projection)

private theorem scaledFullAreaProper_eq_raw_class (C : QuotientClassicalGeometry)
    (G : SurfaceGroup) (l : SL2Lift (Deck G))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (z : ℍ)
    (L : ℝ) (hL : 0 < L) :
    toProperGP (scaledFullAreaProper l.group (projection l.group z) L hL) =
      (properGHPToGP ∘ properGHPRescale L⁻¹ (inv_pos.mpr hL) ((vWP*L^4)⁻¹).toNNReal)
        (toProperGHP (quotientPointedAt C G (WP.V5.Local.Representation.projection G z))) := by
  rw [← lifted_fullAreaProper_eq_rootedNativeClass C G l z,Function.comp_apply,
    properGHPRescale_mk,properGHPToGP_mk]
  rfl

/-- The original untrimmed infinite and finite mesoscopic logarithmic
volume exponents use the same native group, mark and full volume as
Theorem 21.1. Only the separate continuous-profile assertion uses the
simultaneous Brownian-plane no-sphere-mass property. -/
theorem actual_Corollary21_2_exponents_of_BC_CLG_sources :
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
        ∃ hLift : NativeSeedLiftExists A,
          (∀ ε : ℝ, 0 < ε → Tendsto (fun L : Ioi (0:ℝ) => supportedSeedLaw S
            {d | ε ≤ |Real.log (nativeRootedBallAreaOfExistence A hLift d L).toReal / Real.log (L:ℝ) - 4|})
              atTop (𝓝 0)) ∧
          ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
            Tendsto (fun n => L n / Real.sqrt (Real.sqrt ((n+2 : ℕ) : ℝ))) atTop (𝓝 0) →
            ∀ ε : ℝ, 0 < ε → Tendsto (fun n => strictMarkedLaw (n+1)
              {q | ε ≤ |Real.log (finiteRootedBallArea F q (L n)).toReal / Real.log (L n) - 4|})
                atTop (𝓝 0) := by
  obtain ⟨spineScale,hSpineScale,hFull⟩ :=
    actual_Theorem21_1_of_BC_CLG_sources (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨spineScale,hSpineScale,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hBB Z hZ hPath μS μP S₀ P₀
    hGeo hMarks hTangent ΩF _ PF _ tree hTree hTreeLaw hFiniteSource
  obtain ⟨hLift, _, hRaw, _, hRawWeak, hFiniteWeak⟩ :=
    hFull C F A B hs W D S ΩB νB BB hBB Z hZ hPath μS μP
      hGeo hMarks hTangent ΩF PF tree hTree hTreeLaw hFiniteSource
  have hEscape := actual_source_escape_of_any_positive_scale spineScale hSpineScale
    halfType S ΩB νB BB hBB Z hZ hPath
  let infinite : ProbabilityMeasure SupportedSeed :=
    ⟨supportedSeedLaw S,supportedSeedLaw_probability S hEscape⟩
  let finite (n : ℕ) : ProbabilityMeasure StrictMarkedCode :=
    ⟨strictMarkedLaw (n+1),
      (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp (by
        rw [strictMarkedLaw_map_val _ (by omega)]
        exact markedCodeLaw_probability ⟨0,le_rfl,Real.pi_pos⟩ _ (by omega))⟩
  refine ⟨hLift, ?_⟩
  constructor
  · intro ε hε
    have hCofinal (a : ℝ) : ∃ z : Ioi (0:ℝ), a ≤ (z:ℝ) :=
      ⟨⟨max a 1,mem_Ioi.mpr (zero_lt_one.trans_le (le_max_right a 1))⟩,le_max_left _ _⟩
    have hVal : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (Subtype.mono_coe _) hCofinal
    let _ : (atTop : Filter (Ioi (0:ℝ))).IsCountablyGenerated := by
      rw [←comap_embedding_atTop (e := (Subtype.val : Ioi (0:ℝ) → ℝ)) (fun _ _ => Iff.rfl) hCofinal]
      infer_instance
    apply tendsto_of_seq_tendsto
    intro s hs'
    let L (n : ℕ) : ℝ := s n
    have hL (n : ℕ) : 0 < L n := (s n).property
    let rescale (n : ℕ) := properGHPToGP ∘ properGHPRescale (L n)⁻¹
      (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal
    have hObs (n : ℕ) : Measurable (rescale n) :=
      continuous_properGHPToGP.measurable.comp (measurable_properGHPRescale _ _ _)
    let read (n : ℕ) (d : SupportedSeed) :=
      toProperGP (scaledFullAreaProper (seedNativeLift A d).group
        (projection (seedNativeLift A d).group (seedPoint d.val)) (L n) (hL n))
    have hRead (n : ℕ) : read n = rescale n ∘ supportedGraftClass A := by
      funext d
      dsimp only [read]
      rw [scaledFullAreaProper_eq_raw_class C]
      exact congrArg (rescale n) (supportedGraftClass_eq_native C A d (A d)).symm
    have hMeas (n : ℕ) : Measurable (read n) :=
      hRead n ▸ (hObs n).comp (measurable_supportedGraftClass C A)
    let raw (n : ℕ) : ProbabilityMeasure ProperGP :=
      ⟨nativeScaledRawProperLaw A S (L n)⁻¹ (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,
        hRaw (s n)⟩
    have hLaw (n : ℕ) : infinite.map (read n) = raw n := by
      apply Subtype.ext
      change (supportedSeedLaw S).map (read n) =
        ((supportedSeedLaw S).map (supportedGraftClass A)).map (rescale n)
      rw [hRead,Measure.map_map (hObs n) (measurable_supportedGraftClass C A)]
    have hWeak : Tendsto (fun n => infinite.map (read n)) atTop
        (𝓝 (μP.map (fun w => toProperGP (labelledPlane w.val)))) := by
      simp_rw [hLaw]
      simpa only [raw,L,Function.comp_def] using hRawWeak.comp hs'
    exact @actual_brownian_plane_exponent_of_borel_localGP_laws
      (fun _ => SupportedSeed) (fun _ => inferInstance) (fun _ => infinite) μP
      (fun _ d => (seedNativeLift A d).group)
      (fun _ _ => inferInstance) (fun _ _ => inferInstance)
      (fun _ d => projection (seedNativeLift A d).group (seedPoint d.val))
      L hL (hVal.comp hs') hMeas hWeak ε hε
  · intro L hL hLim hMeso
    let rescale (n : ℕ) := properGHPToGP ∘ properGHPRescale (L n)⁻¹
      (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal
    have hObs (n : ℕ) : Measurable (rescale n) :=
      continuous_properGHPToGP.measurable.comp (measurable_properGHPRescale _ _ _)
    let read (n : ℕ) (q : StrictMarkedCode) :=
      toProperGP (scaledFullAreaProper (finiteMarkedLift F q).group
        (projection (finiteMarkedLift F q).group (developedPoint F q)) (L n) (hL n))
    have hRead (n : ℕ) : read n = rescale n ∘ finiteMarkedClass C F := by
      funext q
      dsimp only [read]
      rw [scaledFullAreaProper_eq_raw_class C,Function.comp_apply]
      rfl
    have hMeas (n : ℕ) : Measurable (read n) :=
      hRead n ▸ (hObs n).comp (measurable_finiteMarkedClass C F)
    let raw (n : ℕ) : ProbabilityMeasure ProperGP :=
      ⟨finiteScaledRawProperLaw C B (n+1) (hs n) (L n)⁻¹
        (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,
        finiteScaledRawProperLaw_probability C F B (n+1) (by omega) (hs n) (W n) (D n) _ _ _⟩
    have hLaw (n : ℕ) : (finite n).map (read n) = raw n := by
      apply Subtype.ext
      change (strictMarkedLaw (n+1)).map (read n) =
        (wpGHPLaw C B 0 ((n+1)+2) (hs n)).map (rescale n)
      rw [hRead,actual_wp_strict_marked_code_class_law C (by omega) (D n),
        Measure.map_map (hObs n) (measurable_finiteCodeClass C F)]
      simp_rw [finiteCodeClass_eq_native C F]
    have hWeak : Tendsto (fun n => (finite n).map (read n)) atTop
        (𝓝 (μP.map (fun w => toProperGP (labelledPlane w.val)))) := by
      simpa only [hLaw] using (hFiniteWeak L hL hLim hMeso).2
    exact @actual_brownian_plane_exponent_of_borel_localGP_laws
      (fun _ => StrictMarkedCode) (fun _ => inferInstance) finite μP
      (fun _ q => (finiteMarkedLift F q).group)
      (fun _ _ => inferInstance) (fun _ _ => inferInstance)
      (fun _ q => projection (finiteMarkedLift F q).group (developedPoint F q))
      L hL hLim hMeas hWeak

end WP.V5.Brownian.BC.WPQStarClassCoupling
