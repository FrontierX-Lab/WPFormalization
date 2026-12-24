import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteBCContourAssembly
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualMesoscopicProjectedFromSources
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualMesoscopicRawFromSources

/-! The four original conclusions of Theorem 21.1 with the same
strict WP and Brownian source telescope. -/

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
open PhysicalLabelCutoff FiniteWPAreaLaw InfiniteAreaClassLaw InfiniteGraftBorel
open QInfiniteRealization GraftRealizationProposal RootSourceAttachment
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper WP.V5.MeasuredGeometry.CompactGlobal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.V5.Local.WindowProjective WP.V5.Stage1
open WP.Probability.SpineClassicalProposal
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open WP.V5.MeasuredGeometry.CompactBallRestriction
open WP.V5.Brownian.Classical.ConditionalTransport WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H} {hc : CompleteAmbient M}

/-- All four limits of Theorem 21.1 on a common original pair of
probability sources. If the Lean index is n, the original finite sphere
is S_(n+2), with n+3 cusps. The extra scale condition applies solely
to the two finite mesoscopic branches. -/
theorem actual_Theorem21_1_of_BC_CLG_sources :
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
  obtain ⟨spineScale,hSpineScale,hProject⟩ :=
    actual_projected_plane_weak_of_BC_CLG_sources (G := G) (H := H) (M := M) (hc := hc)
  obtain ⟨rawScale,_,hRaw⟩ :=
    actual_raw_plane_weak_of_BC_CLG_sources (G := G) (H := H) (M := M) (hc := hc)
  obtain ⟨finiteScale,_,hFinite⟩ :=
    actual_mesoscopic_projected_plane_weak_of_BC_CLG_sources (G := G) (H := H) (M := M) (hc := hc)
  obtain ⟨rawFiniteScale,_,hRawFinite⟩ :=
    actual_mesoscopic_raw_plane_weak_of_BC_CLG_sources (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨spineScale,hSpineScale,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hBB Z hZ hPath μS μP S₀ P₀
    hGeo hMarks hTangent ΩF _ PF _ tree hTree hTreeLaw hFiniteSource
  have hPathAt (a : ℝ) : ∃ U : ΩB → Path, AEMeasurable U νB ∧
      ∀ᵐ ω ∂νB, ∀ t : Time, (U ω).val t = a * BB ⟨t.val,t.property.1⟩ ω := by
    let U (ω : ΩB) := scalePath (a/spineScale) (Z ω)
    refine ⟨U,(measurable_scalePath _).comp_aemeasurable hZ,?_⟩
    filter_upwards [hPath] with ω hω t
    change (a/spineScale) * (Z ω).val t = _
    rw [hω t]
    field_simp [hSpineScale.ne']
  obtain ⟨U,hU,hUP⟩ := hPathAt rawScale
  have hEscape := actual_source_escape_of_any_positive_scale spineScale hSpineScale
    halfType S ΩB νB BB hBB Z hZ hPath
  let hLift := native_seed_lifts_exist A
  have hP (L : Ioi (0 : ℝ)) : IsProbabilityMeasure
      (nativeScaledProjectedProperLawOfExistence A hLift S (L : ℝ)⁻¹
        (inv_pos.mpr L.property) ((vWP * (L : ℝ)^4)⁻¹).toNNReal) := by
    rw [nativeScaledProjectedProperLawOfExistence_eq]
    exact nativeScaledProjectedProperLaw_probability A S hEscape _ _ _
  let hR (L : Ioi (0:ℝ)) := nativeScaledRawProperLaw_probability C A S hEscape
    (L:ℝ)⁻¹ (inv_pos.mpr L.property) ((vWP*(L:ℝ)^4)⁻¹).toNNReal
  let projectedLawAtScale (L : Ioi (0:ℝ)) : ProbabilityMeasure ProperGHP := ⟨_,hP L⟩
  let rawLawAtScale (L : Ioi (0:ℝ)) : ProbabilityMeasure ProperGP := ⟨_,hR L⟩
  let planeGHP := μP.map (fun w => toProperGHP (labelledPlane w.val))
  let planeGP := μP.map (fun w => toProperGP (labelledPlane w.val))
  have hCofinal (a : ℝ) : ∃ z : Ioi (0:ℝ), a ≤ (z : ℝ) :=
    ⟨⟨max a 1,mem_Ioi.mpr (zero_lt_one.trans_le (le_max_right a 1))⟩,le_max_left a 1⟩
  have hVal : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ) atTop atTop :=
    (tendsto_atTop_atTop_of_monotone (Subtype.mono_coe _) hCofinal)
  let _ : (atTop : Filter (Ioi (0:ℝ))).IsCountablyGenerated := by
    rw [← comap_embedding_atTop (e := (Subtype.val : Ioi (0:ℝ) → ℝ))
      (fun _ _ => Iff.rfl) hCofinal]
    infer_instance
  have hInfinity (s : ℕ → Ioi (0:ℝ)) (hs' : Tendsto s atTop atTop) :
      Tendsto (projectedLawAtScale ∘ s) atTop (𝓝 planeGHP) ∧ Tendsto (rawLawAtScale ∘ s) atTop (𝓝 planeGP) := by
    let L (n : ℕ) : ℝ := (s n : ℝ)
    have hL (n : ℕ) : 0 < L n := (s n).property
    have hLim : Tendsto L atTop atTop := hVal.comp hs'
    obtain ⟨_,_,hPWeak⟩ := hProject C F A B hs W D S ΩB νB BB hBB Z hZ hPath
      L hL hLim μS μP hGeo hMarks hTangent ΩF PF tree hTree hTreeLaw hFiniteSource
    obtain ⟨_,hRWeak⟩ := hRaw C F A B hs W D S ΩB νB BB hBB U hU hUP L hL hLim μS μP
      hGeo hMarks hTangent ΩF PF tree hTree hTreeLaw hFiniteSource
    exact ⟨hPWeak,hRWeak⟩
  refine ⟨hLift, hP, hR,tendsto_of_seq_tendsto (fun s hs' => (hInfinity s hs').1),
    tendsto_of_seq_tendsto (fun s hs' => (hInfinity s hs').2),?_⟩
  intro L hL hLim hMeso
  obtain ⟨V,hV,hVP⟩ := hPathAt finiteScale
  obtain ⟨W',hW',hW'P⟩ := hPathAt rawFiniteScale
  exact ⟨hFinite C F A B hs W D S ΩB νB BB hBB V hV hVP L hL hLim hMeso μS μP
    hGeo hMarks hTangent ΩF PF tree hTree hTreeLaw hFiniteSource,
    hRawFinite C F A B hs W D S ΩB νB BB hBB W' hW' hW'P L hL hLim hMeso μS μP
      hGeo hMarks hTangent ΩF PF tree hTree hTreeLaw hFiniteSource⟩

private abbrev SLOrbitSurface := WP.Geometry.HyperbolicModel.OrbitSurface

local instance (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    DiscreteTopology (finiteStrictLift F t).group :=
  CoherentLift.lift_discrete _ (finiteStrictLift F t)

local instance (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    IsCancelSMul (finiteStrictLift F t).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree _ (finiteCofiniteGroup F t).val.property.2
  exact CoherentLift.lift_free _ (finiteStrictLift F t)

local instance (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    Fintype (ParabolicCuspClass (finiteStrictLift F t).group) := by
  let _ : Finite (ParabolicCuspClass (finiteStrictLift F t).group) :=
    finite_parabolicCuspClass _ (finiteStrictLift_area_ne_top F t)
  exact Fintype.ofFinite _

/-- The four original limits of Theorem 21.1 from the ordinary
Budd–Curien and Curien–Le Gall source estimates on the same actual
finite and infinite WP laws. The Y.13 contour and area input is
produced by the finite assembly. -/
theorem actual_Theorem21_1_of_BC_developed_CLG_sources :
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
        ∀ (code : ∀ n, ΩF n → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
        (hCodeLaw : ∀ n, (PF n).map (code n) = μS.toMeasure)
        (abscissa : StrictFiniteTree 0 → I → ℝ) (hMono : ∀ t, Monotone (abscissa t))
        (hAbscissa : ∀ u, Measurable (fun t => abscissa t u))
        (good : ∀ n, Set (ΩF n))
        (hGood : Tendsto (fun n => PF n (good n)ᶜ) atTop (𝓝 0))
        (err : ∀ n, ΩF n → ℝ),
        let Γ (n : ℕ) (w : ΩF n) := finiteCofiniteGroup F (tree n w)
        let hΓ (n : ℕ) := (measurable_finiteCofiniteGroup F).comp (hTree n)
        let l (n : ℕ) (w : ΩF n) := finiteStrictLift F (tree n w)
        let s (n : ℕ) := (((n+1 : ℕ) : ℝ))^(-(1/4:ℝ))
        let X (n : ℕ) (w : ΩF n) := range (originalSphereUnitCuspProjection (l n w).group)
        let H (n : ℕ) (w : ΩF n) (j : Fin ((tree n w).val.1.numLeaves+2))
            (x : SLOrbitSurface (l n w).group) :=
          liftForward (Γ n w).val (l n w) x ∈ cuspUnitHorocycle (F.realize (tree n w)).cusps j
        let d (n : ℕ) := 19 * Real.log (((n+1 : ℕ) : ℝ)) ^ 2
        let e (n : ℕ) := Real.log (8 * (((n+1 : ℕ) : ℝ)))
        let times (n : ℕ) (w : ΩF n) := actualFiniteContourLeafTimes n (tree n w)
        let time (q : StrictFiniteTree 0 × ℍ) :=
          developedContourTime (abscissa q.1)
            (((finiteOriginUnitFrame q.1 (F.realize q.1))⁻¹) • finiteOriginLift F q).re
        let contourTime (n : ℕ) (w : ΩF n × ℍ) := time (tree n w.1,w.2)
        let ρ (n : ℕ) := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
        let _ : ∀ n, IsMarkovKernel (ρ n) := fun n => fullAreaLeafTimeKernel_isMarkov
          (Γ n) (hΓ n) (times n) (fun i => (measurable_actualFiniteContourLeafTimes n i).comp (hTree n))
          (contourTime n) ((measurable_finiteOriginContourTime F abscissa hMono hAbscissa).comp
            (((hTree n).comp measurable_fst).prodMk measurable_snd))
        let distToHorocycle (n : ℕ) (w : ΩF n × (I × ℍ)) :=
          infDist (WP.Geometry.HyperbolicModel.OrbitSurface.projection (l n w.1).group w.2.2)
            (actualFiniteContourHorocycle F n (tree n w.1) w.2.1)
        let bm (n : ℕ) (w : ΩF n) (t u : I) :=
          cWP * (chainEDistance (finiteTreeSame 1 (code n w).1) (finiteCost 1 (code n w).2) t u).toReal
        (∀ n w, w ∈ good n → ∀ x ∈ X n w, ∃ j y, H n w j y ∧ dist x y ≤ d n) →
        (∀ n w, w ∈ good n →
          ∃ (j : Fin ((tree n w).val.1.numLeaves+1)) (u v : SLOrbitSurface (l n w).group),
            H n w ⟨(tree n w).val.1.numLeaves+1,by omega⟩ u ∧ H n w ⟨j.val,by omega⟩ v ∧ dist u v ≤ e n) →
        (∀ n w t u, |s n * actualFiniteContourProxyDistance F n (tree n w) t u - bm n w t u| ≤ err n w) →
        (∀ ε > 0, Tendsto (fun n => PF n {w | ε < err n w}) atTop (𝓝 0)) →
        (∀ ε > 0, Tendsto (fun n => (PF n ⊗ₘ ρ n) {w | ε < s n * distToHorocycle n w}) atTop (𝓝 0)) →
        WeakInProbabilityToUniform PF (fun n => (ρ n).fst) →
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
  obtain ⟨spineScale,hSpineScale,hLimit⟩ :=
    actual_Theorem21_1_of_BC_CLG_sources (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨spineScale,hSpineScale,?_⟩
  intro C F A B hs W Dict S ΩB _ νB _ BB hBB Z hZ hPath μS μP S₀ P₀
    hGeo hMarks hTangent ΩF _ PF _ tree hTree hTreeLaw code hCode hCodeLaw
    abscissa hMono hAbscissa good hGood err Γ hΓ l s X H d e times time contourTime ρ _ distToHorocycle bm
    hDensity hOrigin hProxy hErr hNear hUniform
  have hFinite := (actual_finite_marked_Y13_of_BC_developed_sources PF F μS tree hTree hTreeLaw code hCode
    hCodeLaw abscissa hMono hAbscissa good hGood err hDensity hOrigin hProxy hErr hNear hUniform).1
  exact hLimit C F A B hs W Dict S ΩB νB BB hBB Z hZ hPath μS μP hGeo hMarks hTangent
    ΩF PF tree hTree hTreeLaw hFinite

end WP.V5.Brownian.BC.WPQStarClassCoupling
