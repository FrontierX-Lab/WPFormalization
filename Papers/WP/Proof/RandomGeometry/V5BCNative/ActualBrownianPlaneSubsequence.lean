import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBrownianPlaneCanonical
import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginalSourceFCLT.Wiener

/-! The original Brownian-plane limit using the finite comparison on further subsequences. -/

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

/-- All four original limits of Theorem 21.1 use the same finite law
assembled from the paper's further-subsequence comparison. -/
theorem actual_Theorem21_1_of_finite_subsequence_sources :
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
      StrictFiniteBCFurtherSubsequenceSources F μS →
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
  intro C F A B hs W D μS μP hMatrices hTangent hFinite S
  let Ω := C(ℝ≥0, ℝ)
  let ν := standardWienerPathLaw.toMeasure
  let BB (t : ℝ≥0) (ω : Ω) := ω t
  have hBB : IsBrownianReal BB ν := coordinate_isBrownian_standardWienerPathLaw
  let Z := scaledUnitWienerPath
  have hZ (a : ℝ) : AEMeasurable (Z a) ν := (measurable_scaledUnitWienerPath a).aemeasurable
  have hRead (a : ℝ) : ∀ᵐ ω ∂ν, ∀ t : Time,
      (Z a ω).val t = a * BB ⟨t.val, t.property.1⟩ ω := ae_of_all _ fun _ _ => rfl
  have hY13 := (actual_finite_marked_Y13_of_further_subsequence_sources F μS hFinite).1
  have hGeo := actual_unitSphere_root_geodesic_ae_of_CLG_source μS μP hTangent
  have hMarks := original_empirical_reroot_of_finite_distance_matrices μS.toMeasure hMatrices
  obtain ⟨spineScale, hSpineScale, hProjected⟩ :=
    actual_projected_plane_weak_of_finite_law_and_tangent_coupling
      (G := G) (H := H) (M := M) (hc := hc)
  have hEscape := actual_source_escape_of_any_positive_scale spineScale hSpineScale halfType S Ω ν BB hBB
    (Z spineScale) (hZ spineScale) (hRead spineScale)
  let hLift := native_seed_lifts_exist A
  have hP (L : Ioi (0 : ℝ)) : IsProbabilityMeasure
      (nativeScaledProjectedProperLawOfExistence A hLift S (L : ℝ)⁻¹
        (inv_pos.mpr L.property) ((vWP * (L : ℝ)^4)⁻¹).toNNReal) := by
    rw [nativeScaledProjectedProperLawOfExistence_eq]
    exact nativeScaledProjectedProperLaw_probability A S hEscape _ _ _
  let hR (L : Ioi (0 : ℝ)) := nativeScaledRawProperLaw_probability C A S hEscape
    (L : ℝ)⁻¹ (inv_pos.mpr L.property) ((vWP*(L : ℝ)^4)⁻¹).toNNReal
  let proj (L : Ioi (0 : ℝ)) : ProbabilityMeasure ProperGHP := ⟨_, hP L⟩
  let raw (L : Ioi (0 : ℝ)) : ProbabilityMeasure ProperGP := ⟨_, hR L⟩
  let planeGHP := μP.map (fun w => toProperGHP (labelledPlane w.val))
  let planeGP := μP.map (fun w => toProperGP (labelledPlane w.val))
  have hPlane : planeGHP.map properGHPToGP = planeGP := by
    apply Subtype.ext
    change ((μP.toMeasure.map _).map properGHPToGP) = μP.toMeasure.map _
    rw [Measure.map_map continuous_properGHPToGP.measurable measurable_nonnegative_labelledPlane_proper]
    rfl
  have hCofinal (a : ℝ) : ∃ z : Ioi (0 : ℝ), a ≤ (z : ℝ) :=
    ⟨⟨max a 1, mem_Ioi.mpr (zero_lt_one.trans_le (le_max_right a 1))⟩, le_max_left a 1⟩
  have hVal : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (Subtype.mono_coe _) hCofinal
  let _ : (atTop : Filter (Ioi (0 : ℝ))).IsCountablyGenerated := by
    rw [← comap_embedding_atTop (e := (Subtype.val : Ioi (0 : ℝ) → ℝ))
      (fun _ _ => Iff.rfl) hCofinal]
    infer_instance
  have hLimits (s : ℕ → Ioi (0 : ℝ)) (hs' : Tendsto s atTop atTop) :
      Tendsto (proj ∘ s) atTop (𝓝 planeGHP) ∧ Tendsto (raw ∘ s) atTop (𝓝 planeGP) := by
    let L (n : ℕ) : ℝ := (s n : ℝ)
    have hL (n : ℕ) : 0 < L n := (s n).property
    have hLim : Tendsto L atTop atTop := hVal.comp hs'
    obtain ⟨hProb, hProj⟩ := hProjected C F A B hs W D S Ω ν BB hBB
      (Z spineScale) (hZ spineScale) (hRead spineScale) L hL hLim μS μP hGeo hMarks hTangent hY13
    refine ⟨hProj, ?_⟩
    exact hPlane ▸ actual_native_untrimmed_weak_of_projected C A S hEscape L hL hLim
      planeGHP hProb hProj
  refine ⟨hLift, hP, hR, tendsto_of_seq_tendsto (fun s hs' => (hLimits s hs').1),
    tendsto_of_seq_tendsto (fun s hs' => (hLimits s hs').2), ?_⟩
  intro L hL hLim hMeso
  let seq (n : ℕ) : Ioi (0 : ℝ) := ⟨L n, hL n⟩
  have hSeq : Tendsto seq atTop atTop :=
    tendsto_atTop.2 fun b => (tendsto_atTop.1 hLim (b : ℝ)).mono fun _ hn => hn
  obtain ⟨cP, _, hFiniteProjected⟩ :=
    actual_finite_projected_mesoscopic_weak_of_native_weak (G := G) (H := H) (M := M) (hc := hc)
  obtain ⟨cR, _, hFiniteRaw⟩ :=
    actual_finite_raw_mesoscopic_weak_of_native_weak (G := G) (H := H) (M := M) (hc := hc)
  have hNative := hLimits seq hSeq
  exact ⟨hFiniteProjected C F A B hs W D S Ω ν BB hBB (Z cP) (hZ cP) (hRead cP)
      L hL hLim hMeso planeGHP (fun n => hP (seq n)) hNative.1,
    hFiniteRaw C F A B hs W D S Ω ν BB hBB (Z cR) (hZ cR) (hRead cR)
      L hL hMeso planeGP (fun n => hR (seq n)) hNative.2⟩

/-- The original volume profiles and exponents from the same finite
further-subsequence sources as Theorem 21.1. -/
theorem actual_Corollary21_2_of_finite_subsequence_sources :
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
      StrictFiniteBCFurtherSubsequenceSources F μS →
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
  intro C F A B hs W D μS μP hMatrices hTangent hFinite hAC S
  obtain ⟨_, _, hRaw, _, hRawWeak, hFiniteWeak⟩ := actual_Theorem21_1_of_finite_subsequence_sources
    C F A B hs W D μS μP hMatrices hTangent hFinite
  have hEscape := actual_source_escape_of_any_positive_scale 1 zero_lt_one halfType S
    (C(ℝ≥0, ℝ)) standardWienerPathLaw.toMeasure (fun t ω => ω t)
    coordinate_isBrownian_standardWienerPathLaw (scaledUnitWienerPath 1)
    (measurable_scaledUnitWienerPath 1).aemeasurable (ae_of_all _ fun _ _ => rfl)
  exact actual_radial_profile_of_original_raw_laws C F A B hs W D S μP
    (supportedSeedLaw_probability S hEscape) hRaw hRawWeak
    (fun L hL hLim hMeso => (hFiniteWeak L hL hLim hMeso).2) hAC

end WP.V5.Brownian.BC.WPQStarClassCoupling
