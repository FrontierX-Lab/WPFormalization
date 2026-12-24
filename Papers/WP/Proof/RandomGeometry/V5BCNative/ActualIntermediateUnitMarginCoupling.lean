import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.IntermediateProjectedTV

/-! The original fixed-scale intermediate coupling with its unit margin
in Appendix Y.7, using one physical sample for the raw and clipped balls. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGluing RootPrefixGeometry RootSourceAttachment PhysicalLabelCutoff
open FiniteMarkedBorel FiniteWPAreaLaw InfiniteAreaClassLaw InfiniteGraftBorel
open QInfiniteRealization GraftRealizationProposal WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.AnalyticClosure WP.V5.MeasuredGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel WP.V5.Local.AreaRootedClasses
open WP.External WP.External.HyperbolicPacking WP.Probability.SpineClassicalProposal

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H} {hc : CompleteAmbient M}

/-- At the exact intermediate size, the common sample has the original
WP and q-star marginals. Outside one exception it identifies the smooth
raw ball with a unit extra margin and the measured projected observation
ball, with a uniform `K * α^(2/3)` upper bound on the limiting exception. -/
theorem actual_intermediate_wp_couplings_with_unit_margin :
    ∃ σ : ℝ, 0 < σ ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
        (BB : ℝ≥0 → Ω → ℝ), IsBrownianReal BB ν →
        ∀ Z : Ω → Path, AEMeasurable Z ν →
        (∀ᵐ ω ∂ν, ∀ t : Time, (Z ω).val t = σ * BB ⟨t.val,t.property.1⟩ ω) →
        ∀ (R α : ℝ) (hR : 0 < R) (hα : 0 < α), α < 1 →
        ∃ (hLift : NativeSeedLiftExists A) (β : ℝ) (hβ : 0 < β) (Q : Ioi (0 : ℝ) → Measure CodeJoined)
            (E : Ioi (0 : ℝ) → Set CodeJoined),
          let m (n : Ioi (0 : ℝ)) := intermediateSize R α n.val
          let k n := m n - 2
          let r (n : Ioi (0 : ℝ)) : ℝ≥0 :=
            ⟨β * Real.sqrt (Real.sqrt (m n : ℝ)), mul_nonneg hβ.le (Real.sqrt_nonneg _)⟩
          let radius (n : Ioi (0 : ℝ)) : ℝ≥0 := ⟨R * n.val, (mul_pos hR n.property).le⟩
          (∀ n, IsProbabilityMeasure (Q n) ∧ MeasurableSet (E n)) ∧
          limsup (fun n => (Q n).real (E n)) atTop ≤ K * twoThirds α ∧
          ∀ᶠ n in atTop,
            k n + 2 = m n ∧ (radius n : ℝ) + 1 ≤ (r n : ℝ) ∧
            IsProbabilityMeasure (classCoupling C F A (Q n)) ∧
            (classCoupling C F A (Q n)).map Prod.fst =
              wpGHPLaw C B 0 ((k n+1)+2) (hs (k n)) ∧
            (classCoupling C F A (Q n)).map Prod.snd = infiniteClassLaw A S ∧
            (supportedJoinedLaw (Q n)).map supportedJoinedInclusion = Q n ∧
            (supportedJoinedLaw (Q n)).map supportedJoinedFiniteMark = strictMarkedLaw (k n+1) ∧
            (supportedJoinedLaw (Q n)).map supportedJoinedNativeMark = supportedSeedLaw S ∧
            (∀ᵐ p ∂Q n, p ∉ E n → ActualClassSmoothSuccess C F A (r n) p) ∧
            (∀ᵐ p ∂supportedJoinedLaw (Q n), supportedJoinedInclusion p ∉ E n →
              (finiteProjectedReadout F).window (radius n) (supportedJoinedFiniteMark p) =
                (nativeProjectedReadoutOfExistence A hLift).window (radius n) (supportedJoinedNativeMark p)) := by
  obtain ⟨σ,hσ,K,hK,hCouple⟩ := actual_wp_q_star_fixed_alpha_couplings
    (G := G) (H := H) (M := M) (hcomplete := hc)
  refine ⟨σ,hσ,K * twoThirds 2,mul_pos hK (twoThirds_pos _ (by norm_num)),?_⟩
  intro C F A B hs W D S Ω _ ν _ BB hBB Z hZ hPath R α hR hα hα1
  let β := min (2 * α) 1
  have hαβ : α < β := lt_min (by linarith) hα1
  have hβ : 0 < β := hα.trans hαβ
  obtain ⟨V,hV,hMatch⟩ := hCouple C F A B hs W D S β hβ (min_le_right _ _)
  obtain ⟨hMarginal,hLimsup,hGeom⟩ := hMatch Ω ν BB hBB Z hZ hPath
  have hEscape := actual_source_escape_of_any_positive_scale σ hσ halfType S Ω ν BB hBB Z hZ hPath
  let m (n : Ioi (0 : ℝ)) := intermediateSize R α n.val
  let k n := m n - 2
  have hCofinal (a : ℝ) : ∃ z : Ioi (0:ℝ), a ≤ (z : ℝ) :=
    ⟨⟨max a 1,mem_Ioi.mpr (zero_lt_one.trans_le (le_max_right a 1))⟩,le_max_left a 1⟩
  have hVal : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (Subtype.mono_coe _) hCofinal
  have hScale : Tendsto (fun n : Ioi (0:ℝ) => R * n.val / α) atTop atTop := by
    have h := hVal.const_mul_atTop (div_pos hR hα)
    convert h using 1
    funext n
    ring
  have hk : Tendsto k atTop atTop :=
    (tendsto_sub_atTop_nat 2).comp
      (tendsto_nat_ceil_atTop.comp ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp hScale))
  let E n := couplingFailure (twoThirds β) β (k n + 2)
  refine ⟨native_seed_lifts_exist A,β,hβ,fun n => V (k n),E,?_,?_,?_⟩
  · exact fun n => ⟨(hV (k n)).1,measurableSet_couplingFailure _ _ _⟩
  · have hβK : K * twoThirds β ≤ (K * twoThirds 2) * twoThirds α := by
      rw [mul_assoc,show twoThirds 2 * twoThirds α = twoThirds (2*α) from
        (Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hα.le).symm]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hβ.le (min_le_left _ _) (by norm_num)) hK.le
    have hVle (j : ℕ) : (V j).real (couplingFailure (twoThirds β) β (j+2)) ≤ 1 := by
      let _ : IsProbabilityMeasure (V j) := (hV j).1
      exact measureReal_le_one
    apply le_of_forall_pos_le_add
    intro ε hε
    apply Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_le atTop (fun _ => measureReal_nonneg))
    have hSmall := eventually_lt_of_limsup_lt
      ((hLimsup.trans hβK).trans_lt (lt_add_of_pos_right _ hε))
      (isBoundedUnder_of_eventually_le (.of_forall hVle))
    exact (hk.eventually hSmall).mono fun _ h => h.le
  · have hGap : Tendsto (fun j : ℕ =>
        (β - α) * Real.sqrt (Real.sqrt ((j+2:ℕ):ℝ))) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))).const_mul_atTop
        (sub_pos.mpr hαβ)
    filter_upwards [hk.eventually hGeom, hk.eventually (hGap.eventually_ge_atTop 1),
      hk.eventually_ge_atTop 1] with n hg hgap hn
    have hm : k n + 2 = m n := by dsimp [k] at hn ⊢; omega
    have hMargin : R * n.val + 1 ≤ β * Real.sqrt (Real.sqrt (m n : ℝ)) := by
      change 1 ≤ (β - α) * Real.sqrt (Real.sqrt ((k n+2:ℕ):ℝ)) at hgap
      rw [hm] at hgap
      have hRL := radius_le_intermediate_cutoff R α n.val hα
      linarith
    have hGood : ∀ᵐ p ∂V (k n), p ∉ E n →
        ActualClassSmoothSuccess C F A
          ⟨β * Real.sqrt (Real.sqrt (m n : ℝ)), mul_nonneg hβ.le (Real.sqrt_nonneg _)⟩ p := by
      simpa only [E,hm] using hg
    have hPush := supportedJoinedInclusion_map_eq (V (k n)) (k n+1) (by omega) S hEscape
      (hV (k n)).2.1 (hV (k n)).2.2.2.1
    have hFiniteMark := supportedJoinedLaw_finiteMark (V (k n)) (k n+1) (by omega) S hEscape
      (hV (k n)).2.1 (hV (k n)).2.2.2.1
    have hNativeMark := supportedJoinedLaw_nativeMark (V (k n)) (k n+1) (by omega) S hEscape
      (hV (k n)).2.1 (hV (k n)).2.2.2.1
    refine ⟨hm,hMargin,(hMarginal (k n)).1,(hMarginal (k n)).2.1,
      (hMarginal (k n)).2.2,hPush,hFiniteMark,hNativeMark,hGood,?_⟩
    rw [← hPush] at hGood
    filter_upwards [ae_of_ae_map supportedJoinedInclusion_measurableEmbedding.measurable.aemeasurable hGood]
      with p hp hpU
    let r : ℝ≥0 := ⟨β * Real.sqrt (Real.sqrt (m n : ℝ)),
      mul_nonneg hβ.le (Real.sqrt_nonneg _)⟩
    let radius : ℝ≥0 := ⟨R * n.val, (mul_pos hR n.property).le⟩
    have hr : 0 < (r : ℝ) := by
      change 0 < β * Real.sqrt (Real.sqrt (m n : ℝ))
      linarith [mul_pos hR n.property]
    exact actual_projected_compact_eq_of_raw_success_one_margin C F A
      (supportedJoinedInclusion p) r radius hr hMargin (hp hpU)
      p.property.1 p.val.2.1 rfl p.property.2

end WP.V5.Brownian.BC.WPQStarClassCoupling
