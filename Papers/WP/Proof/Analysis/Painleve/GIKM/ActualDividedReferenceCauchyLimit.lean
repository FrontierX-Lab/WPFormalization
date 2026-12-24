import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedReferenceSeparation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevDividedFrameNormalization

/-! The complete original contour integral has its first coefficient on the reference ray. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open AddCircle Complex Filter MeasureTheory Metric Set PainleveCauchyActual
open PainleveKapaevActual PainleveSpectralConeActual
open scoped Topology BigOperators Matrix.Norms.Elementwise

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private abbrev refRay (r : ℝ) := spectralConeRay r (Real.pi / 5)

private theorem tendsto_norm_spectralRay (θ : ℝ) :
    Tendsto (fun r : ℝ => ‖spectralConeRay r θ‖) atTop atTop :=
  tendsto_id.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _r hr =>
    (spectralConeRay_norm hr _).symm)

private theorem tendsto_spectralRay_mul_Cauchy {d θ : ℝ} {K : Set ℂ} {T : Type}
    [MeasurableSpace T] {μ : Measure T} {γ g : T → ℂ}
    (hd : 0 < d) (hγ : Measurable γ) (hg : Integrable g μ)
    (hS : ∀ᵐ t ∂μ, γ t ∈ K)
    (hSep : ∀ᶠ r : ℝ in atTop, ∀ w ∈ K,
      d * r ≤ ‖w - spectralConeRay r θ‖) (c : ℂ) :
    Tendsto (fun r : ℝ => spectralConeRay r θ * (c * offContourCauchyIntegral μ γ g (spectralConeRay r θ))) atTop
      (𝓝 (c * (-∫ t, g t ∂μ))) := by
  let L := map (fun r : ℝ => spectralConeRay r θ) atTop
  have hInf : Tendsto (fun z : ℂ => ‖z‖) L atTop := by
    exact tendsto_norm_spectralRay θ
  have hE : ∀ᶠ z in L, ∀ᵐ t ∂μ, d * ‖z‖ ≤ ‖γ t - z‖ := by
    change ∀ᶠ r : ℝ in atTop, ∀ᵐ t ∂μ, d * ‖spectralConeRay r θ‖ ≤ ‖γ t - spectralConeRay r θ‖
    filter_upwards [hSep, eventually_ge_atTop (0 : ℝ)] with r hr hr₀
    exact hS.mono fun t ht => by rw [spectralConeRay_norm hr₀]; exact hr _ ht
  have h := (tendsto_mul_offContourCauchyIntegral hγ hg hInf hd hE).const_mul c
  apply (h.comp (tendsto_map : Tendsto (fun r : ℝ => spectralConeRay r θ) atTop L)).congr
  intro t
  simp only [Function.comp_apply]
  ring

set_option maxHeartbeats 500000 in -- Specialize the five literal contour integrals.
/-- All five original oriented Cauchy components have finite first coefficient
on a common spectral ray separated proportionally from their actual supports. -/
theorem exists_actualDividedCauchySum_spectralRay_coefficient {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (i j : Fin 2) {d θ : ℝ} (hd : 0 < d)
    (hSep : ∀ᶠ r : ℝ in atTop, ∀ k : Fin 5, ∀ w ∈ actualDividedComponentSupport a ρ k,
      d * r ≤ ‖w - spectralConeRay r θ‖) :
    ∃ C : ℂ, Tendsto (fun r : ℝ => spectralConeRay r θ * actualDividedCauchySum a ρ x i j (spectralConeRay r θ))
      atTop (𝓝 C) := by
  have hE (upper : Bool)
      (hD : ∀ᶠ r : ℝ in atTop, ∀ w ∈ actualDividedExteriorSupport a ρ upper,
        d * r ≤ ‖w - spectralConeRay r θ‖) :
      ∃ C : ℂ, Tendsto (fun r : ℝ => spectralConeRay r θ *
        actualDividedExteriorCauchy a ρ x upper i j (spectralConeRay r θ)) atTop (𝓝 C) := by
    let γ (t : ℝ) := actualExteriorHolomorphicChart a upper (t : ℂ)
    let μ := (volume : Measure ℝ).restrict (Ici (a * ρ / 2))
    have hγ : Continuous γ := by unfold γ actualExteriorHolomorphicChart; fun_prop
    have hg : Integrable (actualExteriorAdditiveEntry a x upper i j) μ :=
      actual_divided_exterior_jump_integrableOn h.positiveScale
        (half_pos (mul_pos h.positiveScale h.positiveRadius)) hx hZero upper i j
    have hS : ∀ᵐ t ∂μ, γ t ∈ actualDividedExteriorSupport a ρ upper := by
      rw [actualDividedExteriorSupport_eq_image]
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici]
        with t ht
      exact ⟨t, ht, rfl⟩
    exact ⟨_, tendsto_spectralRay_mul_Cauchy hd hγ.measurable
      (hg.const_mul (actualExteriorDirection upper)) hS hD cauchyFactor⁻¹⟩
  have hK (k : Fin 5) : ∃ C : ℂ, Tendsto
      (fun r : ℝ => spectralConeRay r θ * actualDividedCauchyComponent a ρ x i j k (spectralConeRay r θ))
      atTop (𝓝 C) := by
    have hD := hSep.mono fun _ h => h k
    fin_cases k
    · refine ⟨_, tendsto_spectralRay_mul_Cauchy hd (saddleContour_continuous a).measurable
        (actual_divided_saddle_oriented_jump_integrable h.positiveScale hx hZero i j)
        ?_ hD cauchyFactor⁻¹⟩
      exact .of_forall fun t => mem_range_self t
    · have hV := integrableOn_actualDividedPositiveSegmentJump h hx i j
      have hS : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ).restrict (Icc (a * ρ - 2 * a) a),
          (t : ℂ) ∈ actualDividedPositiveSegmentSupport a ρ := by
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc]
          with t ht
        exact ⟨t, ht, rfl⟩
      exact ⟨_, tendsto_spectralRay_mul_Cauchy hd continuous_ofReal.measurable hV hS hD cauchyFactor⁻¹⟩
    · let c : ℂ := -2 * (a : ℂ)
      let R := a * ρ
      let γ := circleCauchyPoint c R
      have hR := mul_pos h.positiveScale h.positiveRadius
      have hγ : Continuous γ := continuous_const.add (continuous_const.mul (map_continuous _))
      have hS : ∀ᵐ (t : AddCircle (1 : ℝ)) ∂haarAddCircle, γ t ∈ sphere c R := by
        apply Eventually.of_forall
        intro t
        dsimp only [γ]
        rw [mem_sphere, dist_eq_norm, circleCauchyPoint, add_sub_cancel_left, norm_mul,
          fourier_apply, Circle.norm_coe, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hR]
      have ht := tendsto_spectralRay_mul_Cauchy hd hγ.measurable
        (integrable_actualDividedOrientedCircleJump h hx i j) hS hD 1
      refine ⟨-∫ t : AddCircle (1 : ℝ),
        (γ t - c) * actualDividedCircleAdditiveJump a ρ x i j t ∂haarAddCircle, ?_⟩
      change Tendsto (fun r : ℝ => spectralConeRay r θ *
        actualDividedCircleCauchy a ρ x i j (spectralConeRay r θ)) atTop _
      simpa only [one_mul, actualDividedCircleCauchy, physicalCircleCauchy, γ, c, R] using ht
    · exact hE true hD
    · exact hE false hD
  choose C hC using hK
  refine ⟨∑ k, C k, ?_⟩
  simpa only [actualDividedCauchySum, Finset.mul_sum] using
    tendsto_finsetSum Finset.univ (fun k _ => hC k)

/-- The full actual Cauchy contribution vanishes along any such separated ray. -/
theorem tendsto_actualDividedCauchySum_spectralRay {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (i j : Fin 2) {d θ : ℝ} (hd : 0 < d)
    (hSep : ∀ᶠ r : ℝ in atTop, ∀ k : Fin 5, ∀ w ∈ actualDividedComponentSupport a ρ k,
      d * r ≤ ‖w - spectralConeRay r θ‖) :
    Tendsto (fun r : ℝ => actualDividedCauchySum a ρ x i j (spectralConeRay r θ)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_actualDividedCauchySum_spectralRay_coefficient h hx hZero i j hd hSep
  have hInv : Tendsto (fun r : ℝ => (spectralConeRay r θ)⁻¹) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_norm_spectralRay θ)
  have ht := hInv.mul hC
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [(tendsto_norm_spectralRay θ).eventually_gt_atTop 0] with r hr
  rw [← mul_assoc, inv_mul_cancel₀ (norm_pos_iff.mp hr), one_mul]

/-- The finite coefficient on the original reference ray. -/
theorem exists_actualDividedCauchySum_reference_coefficient {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (i j : Fin 2) :
    ∃ C : ℂ, Tendsto (fun r : ℝ => refRay r * actualDividedCauchySum a ρ x i j (refRay r))
      atTop (𝓝 C) := by
  obtain ⟨_, hd, hSep⟩ := exists_actualDividedReference_separation h
  exact exists_actualDividedCauchySum_spectralRay_coefficient h hx hZero i j hd hSep

/-- The actual Cauchy contribution vanishes along the common reference ray. -/
theorem tendsto_actualDividedCauchySum_referenceRay {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (i j : Fin 2) :
    Tendsto (fun r : ℝ => actualDividedCauchySum a ρ x i j (refRay r)) atTop (𝓝 0) := by
  obtain ⟨_, hd, hSep⟩ := exists_actualDividedReference_separation h
  exact tendsto_actualDividedCauchySum_spectralRay h hx hZero i j hd hSep

end WP.Analysis.PainleveKapaevSaddleActual
