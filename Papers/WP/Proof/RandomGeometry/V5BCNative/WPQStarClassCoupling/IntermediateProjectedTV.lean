import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.ProjectedProperScalingTV

/-! The fixed-fraction error on the actual intermediate-size surface
of §21.1. Rounding and the physical unit-cusp buffer are retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal MatrixGroups UpperHalfPlane

universe u v w

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGluing RootPrefixGeometry WP.V5.Brownian.BC.Geometry
open PhysicalLabelCutoff FiniteWPAreaLaw InfiniteAreaClassLaw InfiniteGraftBorel
open QInfiniteRealization GraftRealizationProposal RootSourceAttachment
open WP.V5.MeasuredGeometry WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.V5.Stage1
open WP.Probability.SpineClassicalProposal
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.AnalyticClosure WP.V5.Spectral.ActualFilledNormal

private theorem intermediate_index_tendsto (R α : ℝ) (hR : 0 < R) (hα : 0 < α)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => intermediateSize R α (L n) - 2) atTop atTop := by
  have hm : Tendsto (fun n => (R / α) * L n) atTop atTop :=
    hL.const_mul_atTop (div_pos hR hα)
  have he (n : ℕ) : (R / α) * L n = R * L n / α := by ring
  simp_rw [he] at hm
  exact (tendsto_sub_atTop_nat 2).comp
    (tendsto_nat_ceil_atTop.comp ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp hm))

theorem radius_le_intermediate_cutoff (R α L : ℝ) (hα : 0 < α) :
    R * L ≤ α * Real.sqrt (Real.sqrt (intermediateSize R α L : ℝ)) := by
  have hFourth (x : ℝ) (hx : 0 ≤ x) : (Real.sqrt (Real.sqrt x)) ^ 4 = x := by
    calc
      (Real.sqrt (Real.sqrt x)) ^ 4 = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by ring
      _ = x := by rw [Real.sq_sqrt (Real.sqrt_nonneg x),Real.sq_sqrt hx]
  have hPow : ((R * L / α) ^ 4) ≤
      (Real.sqrt (Real.sqrt (intermediateSize R α L : ℝ))) ^ 4 := by
    rw [hFourth _ (Nat.cast_nonneg _)]
    exact Nat.le_ceil _
  exact (div_le_iff₀ hα).mp (le_of_pow_le_pow_left₀ (by decide) (Real.sqrt_nonneg _) hPow) |>.trans_eq
    (mul_comm _ _)

private theorem probability_tv_le_one {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    totalVariationDistance μ ν ≤ 1 := by
  apply totalVariationDistance_le
  intro s _
  rw [abs_le]
  have hμ : (μ s).toReal ≤ 1 := measureReal_le_one
  have hν : (ν s).toReal ≤ 1 := measureReal_le_one
  have hμ₀ : 0 ≤ (μ s).toReal := ENNReal.toReal_nonneg
  have hν₀ : 0 ≤ (ν s).toReal := ENNReal.toReal_nonneg
  constructor <;> linarith

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H} {hc : CompleteAmbient M}

/-- On the actual rescaled finite and infinite projected laws, the
fixed-α intermediate error is eventually bounded by the printed
(O(α^{2/3})) plus an arbitrarily small positive error. -/
theorem actual_intermediate_projected_joint_window_tv :
    ∃ σ : ℝ, 0 < σ ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType) (α : ℝ), 0 < α → 2 * α ≤ 1 →
        ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
          (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
          ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = σ * BB ⟨t.val,t.property.1⟩ ω) →
          ∀ (R : ℝ≥0), 0 < R →
          ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
          ∀ (I : Type) (ρ : I → ℝ≥0), (∀ i, ρ i ≤ R) →
          ∀ ε > 0, ∀ᶠ n in atTop,
            let a := (L n)⁻¹
            let ha := inv_pos.mpr (hL n)
            let b := ((vWP * (L n)^4)⁻¹).toNNReal
            let N := intermediateSize R α (L n) - 1
            totalVariationDistance
              ((finiteScaledProjectedProperLaw F N a ha b).map (fun x i => measuredBall x (ρ i)))
              ((nativeScaledProjectedProperLaw A S a ha b).map (fun x i => measuredBall x (ρ i)))
              ≤ K * twoThirds (2 * α) + ε := by
  obtain ⟨σ,hσ,K,hK,hCouple⟩ := actual_wp_qstar_fixed_alpha_projected_joint_window_tv_one_margin
    (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨σ,hσ,K,hK,?_⟩
  intro C F A B hs W D S α hα hα1 ΩB _ νB _ BB hB Z hZ hPath R hR L hL hLlim I ρ hρ ε hε
  have hEscape := actual_source_escape_of_any_positive_scale σ hσ halfType S ΩB νB BB hB Z hZ hPath
  let θ (k : ℕ) : ℝ≥0 :=
    ⟨α * Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)),mul_nonneg hα.le (Real.sqrt_nonneg _)⟩
  have hθ : Tendsto (fun k => (θ k : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))).const_mul_atTop hα
  have hMargin : ∀ᶠ k in atTop, ∀ _ : Unit,
      (θ k : ℝ) + 1 ≤ (2 * α) * Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)) := by
    filter_upwards [hθ.eventually_ge_atTop 1] with k hk u
    change 1 ≤ α * Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)) at hk
    change α * Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)) + 1 ≤
      (2 * α) * Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ))
    linarith
  let V (k : ℕ) := totalVariationDistance
    (finiteProjectedWindowLaw F (k+1) (fun _ : Unit => θ k))
    (nativeProjectedWindowLaw A S (fun _ : Unit => θ k))
  have hLim : limsup V atTop ≤ K * twoThirds (2*α) :=
    hCouple C F A B hs W D S (2 * α) (by positivity) hα1 ΩB νB BB hB Z hZ hPath
      Unit (fun k _ => θ k) hMargin
  have hV (k : ℕ) : V k ≤ 1 := by
    let _ := finiteProjectedWindowLaw_probability F (k+1) (by omega) (fun _ : Unit => θ k)
    let _ := nativeProjectedWindowLaw_probability A S hEscape (fun _ : Unit => θ k)
    exact probability_tv_le_one _ _
  have hSmall := eventually_lt_of_limsup_lt (hLim.trans_lt (lt_add_of_pos_right _ hε))
    (isBoundedUnder_of_eventually_le (.of_forall hV))
  let k (n : ℕ) := intermediateSize R α (L n) - 2
  have hk : Tendsto k atTop atTop := intermediate_index_tendsto R α hR hα L hLlim
  have hSize : ∀ᶠ n in atTop, 2 ≤ intermediateSize R α (L n) := by
    filter_upwards [hk.eventually_ge_atTop 1] with n hn
    change 1 ≤ intermediateSize R α (L n) - 2 at hn
    omega
  filter_upwards [hk.eventually hSmall,hSize] with n hVn hn
  have hIndex : k n + 2 = intermediateSize R α (L n) := by dsimp [k]; omega
  have hIndex' : intermediateSize R α (L n) - 1 = k n + 1 := by dsimp [k]; omega
  let a := (L n)⁻¹
  have ha : 0 < a := inv_pos.mpr (hL n)
  let b := ((vWP * (L n)^4)⁻¹).toNNReal
  have hRadii (i : I) : ρ i / a.toNNReal ≤ θ (k n) := by
    change (↑(ρ i / a.toNNReal) : ℝ) ≤ (θ (k n) : ℝ)
    rw [NNReal.coe_div,Real.coe_toNNReal _ ha.le]
    change (ρ i : ℝ) / (L n)⁻¹ ≤ α * Real.sqrt (Real.sqrt ((k n+2 : ℕ):ℝ))
    rw [div_inv_eq_mul,hIndex]
    exact (mul_le_mul_of_nonneg_right (show (ρ i : ℝ) ≤ R from hρ i) (hL n).le).trans
      (radius_le_intermediate_cutoff R α (L n) hα)
  have hBound := actual_scaled_projected_joint_tv_le_larger F (k n+1) (by omega) A S hEscape
    a ha b (θ (k n)) ρ hRadii
  rw [hIndex']
  exact hBound.trans hVn.le

end WP.V5.Brownian.BC.WPQStarClassCoupling
