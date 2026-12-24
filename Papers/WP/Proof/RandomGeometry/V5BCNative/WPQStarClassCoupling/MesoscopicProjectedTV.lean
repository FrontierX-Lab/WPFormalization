import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.ProjectedProperScalingTV

/-! The same original finite and infinite projected law in the full
mesoscopic scale range of Theorem 21.1. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal MatrixGroups UpperHalfPlane

universe u v w

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGluing RootPrefixGeometry WP.V5.Brownian.BC.Geometry
open FiniteMarkedBorel FiniteUniformRootMark FiniteWPAreaLaw InfiniteAreaClassLaw InfiniteGraftBorel
open QInfiniteRealization GraftRealizationProposal RootSourceAttachment
open WP.V5.MeasuredGeometry WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.V5.Stage1
open WP.Probability.SpineClassicalProposal
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.AnalyticClosure WP.V5.Spectral.ActualFilledNormal

theorem finiteScaledProjectedProperLaw_probability (F : ClassicalFiniteGeometrySource)
    (N : ℕ) (hN : 0 < N) (a : ℝ) (ha : 0 < a) (b : ℝ≥0) :
    IsProbabilityMeasure (finiteScaledProjectedProperLaw F N a ha b) := by
  let _ : IsProbabilityMeasure (strictMarkedLaw N) := by
    apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp
    rw [strictMarkedLaw_map_val N hN]
    exact markedCodeLaw_probability ⟨0,le_rfl,Real.pi_pos⟩ N hN
  exact (Measure.isProbabilityMeasure_map_iff
    ((finiteProjectedReadout F).measurable_scaled_properClass a ha b).aemeasurable).mpr inferInstance

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H} {hc : CompleteAmbient M}

/-- At every mesoscopic scale, the finite and native projected laws have
vanishing joint-window TV for the original rescaled distance and mass.
The fixed buffer comes from the actual cusp clipping construction. -/
theorem actual_mesoscopic_projected_joint_window_tv :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (_C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = σ * BB ⟨t.val,t.property.1⟩ ω) →
        ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
        Tendsto (fun n => L n / Real.sqrt (Real.sqrt ((n+2 : ℕ) : ℝ))) atTop (𝓝 0) →
        ∀ (R : ℝ≥0) (I : Type) (ρ : I → ℝ≥0), (∀ i, ρ i ≤ R) →
        Tendsto (fun n =>
          let a := (L n)⁻¹
          let ha := inv_pos.mpr (hL n)
          let b := ((vWP*(L n)^4)⁻¹).toNNReal
          totalVariationDistance
            ((finiteScaledProjectedProperLaw F (n+1) a ha b).map (fun x i => measuredBall x (ρ i)))
            ((nativeScaledProjectedProperLaw A S a ha b).map (fun x i => measuredBall x (ρ i))))
          atTop (𝓝 0) := by
  obtain ⟨σ,hσ,hCouple⟩ := actual_wp_qstar_projected_joint_window_tv_one_margin
    (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨σ,hσ,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hBB Z hZ hPath L hL hLim hSub R I ρ hρ
  have hEscape := actual_source_escape_of_any_positive_scale σ hσ halfType S ΩB νB BB hBB Z hZ hPath
  let old (n : ℕ) : ℝ≥0 := ⟨(R : ℝ) * L n,mul_nonneg R.property (hL n).le⟩
  let buffer (n : ℕ) : ℝ≥0 := ⟨((R : ℝ)+1) * L n,mul_nonneg (add_nonneg R.property zero_le_one) (hL n).le⟩
  have hBuffer :
      Tendsto (fun n => (buffer n : ℝ) / Real.sqrt (Real.sqrt ((n+2 : ℕ) : ℝ))) atTop (𝓝 0) := by
    change Tendsto (fun n => ((R : ℝ)+1) * L n / Real.sqrt (Real.sqrt ((n+2 : ℕ) : ℝ))) atTop (𝓝 0)
    simpa only [mul_div_assoc,mul_zero] using hSub.const_mul ((R : ℝ)+1)
  have hMargin : ∀ᶠ n in atTop, 0 < (buffer n : ℝ) ∧
      ∀ _ : Unit, (old n : ℝ) + 1 ≤ (buffer n : ℝ) := by
    filter_upwards [hLim.eventually_ge_atTop 1] with n hn
    refine ⟨?_,fun _ => ?_⟩
    · exact mul_pos (add_pos_of_nonneg_of_pos R.property zero_lt_one) (hL n)
    · change (R : ℝ)*L n + 1 ≤ ((R : ℝ)+1)*L n
      linarith
  have hTV := hCouple C F A B hs W D S buffer hBuffer ΩB νB BB hBB Z hZ hPath
    Unit (fun n _ => old n) hMargin
  apply squeeze_zero' (Eventually.of_forall (fun n => by
    let a := (L n)⁻¹
    have ha : 0 < a := inv_pos.mpr (hL n)
    let b := ((vWP*(L n)^4)⁻¹).toNNReal
    let f (x : ProperGHP) (i : I) := measuredBall x (ρ i)
    have hf : Measurable f := Measurable.of_eval (fun i => measurable_properClosedBall _)
    let _ := finiteScaledProjectedProperLaw_probability F (n+1) (by omega) a ha b
    let _ := nativeScaledProjectedProperLaw_probability A S hEscape a ha b
    let _ : IsProbabilityMeasure ((finiteScaledProjectedProperLaw F (n+1) a ha b).map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure ((nativeScaledProjectedProperLaw A S a ha b).map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    exact totalVariationDistance_nonneg ((finiteScaledProjectedProperLaw F (n+1) a ha b).map f)
      ((nativeScaledProjectedProperLaw A S a ha b).map f))) ?_ hTV
  refine Eventually.of_forall (fun n => ?_)
  have hPhysical (i : I) : ρ i / ((L n)⁻¹).toNNReal ≤ old n := by
    change (↑(ρ i / ((L n)⁻¹).toNNReal) : ℝ) ≤ (R : ℝ)*L n
    rw [NNReal.coe_div,Real.coe_toNNReal _ (inv_pos.mpr (hL n)).le,div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right (show (ρ i : ℝ) ≤ R from hρ i) (hL n).le
  exact actual_scaled_projected_joint_tv_le_larger F (n+1) (by omega) A S hEscape
    (L n)⁻¹ (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal (old n) ρ hPhysical

end WP.V5.Brownian.BC.WPQStarClassCoupling
