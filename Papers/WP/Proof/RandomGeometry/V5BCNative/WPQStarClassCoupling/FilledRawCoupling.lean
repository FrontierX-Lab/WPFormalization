import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledDepthEvent

/-! The original raw WP and native BC coupling matches the actual filled
balls off a Borel event of arbitrarily small mass. This uses the true
native depth event on the same raw sample. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology UpperHalfPlane

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot StarFactor RootPrefixGluing RootPrefixGeometry PhysicalLabelCutoff
open FiniteUniformRootMark FiniteMarkedBorel FiniteWPAreaLaw InfiniteAreaClassLaw QInfiniteRealization
open WP.Probability.SpineClassicalProposal WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Statements WP.V5.MeasuredGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.AreaRootedClasses
open WP.External WP.External.HyperbolicPacking

variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : WP.External.HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H}
  {hcomplete : CompleteAmbient M}

/-- For each requested error and fixed filled radius, the original raw
coupling has a measurable exception of at most that mass for all large
indices. The two original filled metric-area balls match sample by sample. -/
theorem actual_wp_qstar_filled_balls_raw_coupling :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hcomplete)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*BB ⟨t.val,t.property.1⟩ ω) →
          ∀ (R : ℝ≥0) (ε : ℝ), 0 < ε →
            ∃ (Q : ℕ → Measure CodeJoined) (bad : ℕ → Set CodeJoined),
              (∀ k, IsProbabilityMeasure (Q k) ∧
                (Q k).map (fun p => p.1.1.1) = markedCodeLaw 0 (k+1) ∧
                (Q k).map Prod.snd = rootSourceLaw S ∧
                (classCoupling C F A (Q k)).map Prod.fst = wpGHPLaw C B 0 ((k+1)+2) (hs k) ∧
                (classCoupling C F A (Q k)).map Prod.snd = infiniteClassLaw A S) ∧
              (∀ k, MeasurableSet (bad k)) ∧
              ∀ᶠ k : ℕ in atTop, (Q k) (bad k) ≤ ENNReal.ofReal ε ∧
                ∀ᵐ p ∂Q k, p ∉ bad k →
                  ∃ (hq : StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2)
                    (d : CompleteDecoration) (_hd : p.2.1 = Sum.inr d)
                    (hd : SeedSupport (attachSource d p.2.2)),
                    compactBallGHP (finiteMarkedFilledPointed F ⟨p.1.1.1,hq⟩) R =
                      compactBallGHP (nativeFilledPointed A ⟨attachSource d p.2.2,hd⟩) R := by
  obtain ⟨σ,hσ,hCouple⟩ := actual_wp_q_star_subscale_couplings (G := G) (H := H) (M := M)
    (hcomplete := hcomplete)
  refine ⟨σ,hσ,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hB Z hZ hr R ε hε
  have hEscape := actual_source_escape_of_any_positive_scale σ hσ halfType S ΩB νB BB hB Z hZ hr
  let := supportedSeedLaw_probability S hEscape
  have hTail := tendsto_native_deep_seed_mass_zero A (supportedSeedLaw S)
  obtain ⟨τ,hτTail⟩ := (hTail.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))).exists
  obtain ⟨r₀,_,hLocal⟩ := filled_ball_eq_of_actual_raw_success_of_native_shallow R τ (Nat.cast_nonneg τ)
  have hPow : Tendsto (fun k : ℕ => Real.sqrt (Real.sqrt ((k+2:ℕ):ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  have hScale : Tendsto (fun k : ℕ => (r₀:ℝ)/Real.sqrt (Real.sqrt ((k+2:ℕ):ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hPow
  obtain ⟨Q,L,_,hQ,hL,hZero,hGood⟩ :=
    hCouple C F A B hs W D S (fun _ => r₀) hScale ΩB νB BB hB Z hZ hr
  have hRootLaw (k : ℕ) : (Q k).map Prod.snd = rootSourceLaw S := (hQ k).1.2.2.2.1
  let bad (k : ℕ) := L k ∪ nativeDeepRawEvent A τ
  refine ⟨Q,bad,?_,fun k => (hL k).union (measurableSet_nativeDeepRawEvent A τ),?_⟩
  · intro k
    exact ⟨(hQ k).1.1,(hQ k).1.2.1,hRootLaw k,(hQ k).2.2.1,(hQ k).2.2.2⟩
  · filter_upwards [hGood,hZero.eventually (gt_mem_nhds (half_pos hε))] with k hSuccess hSmall
    let : IsProbabilityMeasure (Q k) := (hQ k).1.1
    have hOldMass : (Q k) (L k) < ENNReal.ofReal (ε/2) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (Q k) (L k))]
      exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mpr hSmall
    have hDepthMass : (Q k) (nativeDeepRawEvent A τ) < ENNReal.ofReal (ε/2) := by
      rw [nativeDeepRawEvent_measure A τ S (Q k) (hRootLaw k)]
      exact hτTail
    refine ⟨?_,?_⟩
    · apply (measure_union_le _ _).trans
      rw [show ε = ε/2+ε/2 by ring,ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
      exact add_le_add hOldMass.le hDepthMass.le
    · have hSupport := raw_joined_support_ae (Q k) (k+1) (by omega) S hEscape
        (hQ k).1.2.1 (hRootLaw k)
      filter_upwards [hSupport,hSuccess] with p hp hpOld hpGood
      obtain ⟨hq,d,hd,hSupp⟩ := hp
      have hNotOld : p ∉ L k := fun h => hpGood (Or.inl h)
      have hNative : (⟨attachSource d p.2.2,hSupp⟩ : SupportedSeed) ∈ nativeShallowSeeds A τ := by
        classical
        by_contra hn
        exact hpGood (Or.inr ((nativeDeepRawEvent_iff A τ p d hd hSupp).mpr hn))
      exact ⟨hq,d,hd,hSupp,hLocal C F A p r₀ le_rfl (hpOld hNotOld) hq d hd hSupp hNative⟩

end WP.V5.Brownian.BC.WPQStarClassCoupling
