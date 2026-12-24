import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledCouplingSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledBorel
import Papers.WP.Proof.Local.QuotientClassBorel.Restriction
import Papers.WP.Proof.Local.FiniteFactorial.EventTV

/-! Transfer the actual exact filled-ball coupling to total variation on
the exact original filled class marginals. Joint measurability of the filled
distance is the only pending analytic input. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
universe u v w
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology UpperHalfPlane ENNReal NNReal MatrixGroups

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot StarFactor RootPrefixGluing RootPrefixGeometry PhysicalLabelCutoff
open FiniteUniformRootMark FiniteMarkedBorel FiniteWPAreaLaw InfiniteAreaClassLaw QInfiniteRealization
open WP.Probability.SpineClassicalProposal WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.MeasuredGeometry
open WP.V5.Local.QuotientClassBorel WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof
open WP.External WP.External.HyperbolicPacking WP.V5.Stage1
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal

theorem map_tv_le_exception {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (Q : Measure A) [IsFiniteMeasure Q] {f g : A → B} (hf : Measurable f) (hg : Measurable g)
    (E : Set A) (heq : ∀ᵐ a ∂Q, a ∉ E → f a = g a) :
    totalVariationDistance (Q.map f) (Q.map g) ≤ Q.real E := by
  apply totalVariationDistance_le
  intro U hU
  let I := f ⁻¹' U
  let J := g ⁻¹' U
  have hIJ : Q I ≤ Q J + Q E := by
    apply le_trans ?_ (measure_union_le J E)
    apply measure_mono_ae
    filter_upwards [heq] with a ha
    intro hi
    by_cases hb : a ∈ E
    · exact Or.inr hb
    · exact Or.inl (show g a ∈ U from ha hb ▸ hi)
  have hJI : Q J ≤ Q I + Q E := by
    apply le_trans ?_ (measure_union_le I E)
    apply measure_mono_ae
    filter_upwards [heq] with a ha
    intro hi
    by_cases hb : a ∈ E
    · exact Or.inr hb
    · exact Or.inl (show f a ∈ U from (ha hb).symm ▸ hi)
  have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top Q J,measure_ne_top Q E⟩) hIJ
  have h₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top Q I,measure_ne_top Q E⟩) hJI
  rw [ENNReal.toReal_add (measure_ne_top Q J) (measure_ne_top Q E)] at h₁
  rw [ENNReal.toReal_add (measure_ne_top Q I) (measure_ne_top Q E)] at h₂
  change |((Q.map f) U).toReal - ((Q.map g) U).toReal| ≤ (Q E).toReal
  rw [Measure.map_apply hf hU,Measure.map_apply hg hU,abs_le]
  exact ⟨by linarith,by linarith⟩

/-- The filled metric-area law of the *original* finite uniform WP mark. -/
def finiteFilledClassLaw (F : ClassicalFiniteGeometrySource) (N : ℕ) : Measure ProperGHP :=
  (strictMarkedLaw N).map (fun q => toProperGHP (finiteMarkedFilledPointed F q))

/-- The filled metric-area law of the *original* native BC mark. -/
def nativeFilledClassLaw (A : SupportedRealizations) (S : ClassicalSpineSource halfType) : Measure ProperGHP :=
  (supportedSeedLaw S).map (fun q => toProperGHP (nativeFilledPointed A q))

theorem finiteFilledClassLaw_probability (F : ClassicalFiniteGeometrySource) (N : ℕ) (hN : 0 < N)
    (hFinite : Measurable (fun q : StrictMarkedCode => toProperGHP (finiteMarkedFilledPointed F q))) :
    IsProbabilityMeasure (finiteFilledClassLaw F N) := by
  let : IsProbabilityMeasure (strictMarkedLaw N) := by
    apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp
    rw [strictMarkedLaw_map_val N hN]
    exact markedCodeLaw_probability ⟨0,le_rfl,Real.pi_pos⟩ N hN
  exact (Measure.isProbabilityMeasure_map_iff hFinite.aemeasurable).mpr inferInstance

theorem nativeFilledClassLaw_probability (A : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability, ∀ M : ℝ, ∃ k : ℕ, trajectoryLabel w.val k < M)
    (hNative : Measurable (fun d : SupportedSeed => toProperGHP (nativeFilledPointed A d))) :
    IsProbabilityMeasure (nativeFilledClassLaw A S) := by
  let := supportedSeedLaw_probability S he
  exact (Measure.isProbabilityMeasure_map_iff hNative.aemeasurable).mpr inferInstance

private theorem filled_ball_tv_le_own_raw_exception
    (F : ClassicalFiniteGeometrySource) (A : SupportedRealizations)
    (hFinite : Measurable (fun q : StrictMarkedCode => toProperGHP (finiteMarkedFilledPointed F q)))
    (hNative : Measurable (fun d : SupportedSeed => toProperGHP (nativeFilledPointed A d)))
    (Q : Measure CodeJoined) [IsProbabilityMeasure Q] (N : ℕ) (hN : 0 < N)
    (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability, ∀ M : ℝ, ∃ k : ℕ, trajectoryLabel w.val k < M)
    (hc : Q.map (fun p => p.1.1.1) = markedCodeLaw 0 N)
    (hs : Q.map Prod.snd = rootSourceLaw S)
    (R : ℝ≥0) (E : Set CodeJoined) (hE : MeasurableSet E)
    (hMatch : ∀ᵐ p ∂Q, p ∉ E →
      ∃ (hq : StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2)
        (d : CompleteDecoration) (_hd : p.2.1 = Sum.inr d)
        (hd : SeedSupport (attachSource d p.2.2)),
        compactBallGHP (finiteMarkedFilledPointed F ⟨p.1.1.1,hq⟩) R =
          compactBallGHP (nativeFilledPointed A ⟨attachSource d p.2.2,hd⟩) R) :
    totalVariationDistance ((finiteFilledClassLaw F N).map (fun x => measuredBall x R))
      ((nativeFilledClassLaw A S).map (fun x => measuredBall x R)) ≤ Q.real E := by
  let M := supportedJoinedLaw Q
  have hPush : M.map supportedJoinedInclusion = Q := supportedJoinedInclusion_map_eq Q N hN S he hc hs
  let : IsProbabilityMeasure M := by
    apply (Measure.isProbabilityMeasure_map_iff supportedJoinedInclusion_measurableEmbedding.measurable.aemeasurable).mp
    rw [hPush]
    infer_instance
  let f : StrictMarkedCode → CompactGHP := fun q => measuredBall (toProperGHP (finiteMarkedFilledPointed F q)) R
  let g : SupportedSeed → CompactGHP := fun d => measuredBall (toProperGHP (nativeFilledPointed A d)) R
  have hBall : Measurable (fun x : ProperGHP => measuredBall x R) := measurable_properClosedBall R
  have hf : Measurable f := hBall.comp hFinite
  have hg : Measurable g := hBall.comp hNative
  let U := supportedJoinedInclusion ⁻¹' E
  have hEq : ∀ᵐ p ∂M, p ∉ U →
      (f ∘ supportedJoinedFiniteMark) p = (g ∘ supportedJoinedNativeMark) p := by
    rw [← hPush] at hMatch
    filter_upwards [ae_of_ae_map supportedJoinedInclusion_measurableEmbedding.measurable.aemeasurable hMatch] with p hp hpE
    obtain ⟨hq,d,hd,hSupp,h⟩ := hp hpE
    have hd' : d = p.val.2.1 := (Sum.inr.inj hd).symm
    subst d
    change measuredBall (toProperGHP (finiteMarkedFilledPointed F (supportedJoinedFiniteMark p))) R =
      measuredBall (toProperGHP (nativeFilledPointed A (supportedJoinedNativeMark p))) R
    rw [measuredBall_mk,measuredBall_mk]
    exact h
  have hTV := map_tv_le_exception M (hf.comp measurable_supportedJoinedFiniteMark)
    (hg.comp measurable_supportedJoinedNativeMark) U hEq
  rw [← Measure.map_map hf measurable_supportedJoinedFiniteMark,
    ← Measure.map_map hg measurable_supportedJoinedNativeMark,
    supportedJoinedLaw_finiteMark Q N hN S he hc hs,
    supportedJoinedLaw_nativeMark Q N hN S he hc hs] at hTV
  have hMU : M U = Q E := by
    rw [← Measure.map_apply supportedJoinedInclusion_measurableEmbedding.measurable hE,hPush]
  rw [show M.real U = Q.real E from congrArg ENNReal.toReal hMU] at hTV
  change totalVariationDistance ((finiteFilledClassLaw F N).map (fun x => measuredBall x R))
    ((nativeFilledClassLaw A S).map (fun x => measuredBall x R)) ≤ Q.real E
  rw [finiteFilledClassLaw,nativeFilledClassLaw,Measure.map_map hBall hFinite,Measure.map_map hBall hNative]
  exact hTV

local instance filledTVLiftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance filledTVLiftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : WP.External.HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H}
  {hcomplete : CompleteAmbient M}

/-- Actual filled WP windows converge in total variation to the actual
filled native BC windows, once the remaining old-point length identification
is supplied. The two measured laws are the original supported marks. -/
theorem actual_wp_qstar_filled_ball_tv_of_polygon_reverse (anchors : ℕ → ℍ)
    (hReverse : ∀ (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (z w : ℍ),
      groupCountablePolygonCost Γ l anchors z w ≤ intrinsicEDist (groupActualWeight l.group)
        (oldCompactProjection Γ l z) (oldCompactProjection Γ l w)) :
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
            ((nativeFilledClassLaw A S).map (fun x => measuredBall x R))) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,hCouple⟩ := actual_wp_qstar_filled_balls_raw_coupling
    (G := G) (H := H) (M := M) (hcomplete := hcomplete)
  refine ⟨σ,hσ,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hB Z hZ hScale R
  obtain ⟨hFinite,hNative⟩ :=
    measurable_actual_filled_source_classes_of_polygon_reverse C F A anchors hReverse
  have hEscape := actual_source_escape_of_any_positive_scale σ hσ halfType S ΩB νB BB hB Z hZ hScale
  let := nativeFilledClassLaw_probability A S hEscape hNative
  apply tendsto_order.mpr
  refine ⟨?_,?_⟩
  · intro a ha
    exact Eventually.of_forall (fun k => by
      let := finiteFilledClassLaw_probability F (k+1) (by omega) hFinite
      exact ha.trans_le (totalVariationDistance_nonneg _ _))
  intro ε hε
  obtain ⟨Q,E,hQ,hE,hGood⟩ := hCouple C F A B hs W D S ΩB νB BB hB Z hZ hScale R (ε/2) (half_pos hε)
  filter_upwards [hGood] with k hk
  let : IsProbabilityMeasure (Q k) := (hQ k).1
  have hBound := filled_ball_tv_le_own_raw_exception F A hFinite hNative (Q k) (k+1)
    (by omega) S hEscape (hQ k).2.1 (hQ k).2.2.1 R (E k) (hE k) hk.2
  have hMass : (Q k).real (E k) ≤ ε/2 := by
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hk.1
  exact hBound.trans_lt (hMass.trans_lt (half_lt_self hε))

end WP.V5.Brownian.BC.WPQStarClassCoupling
