import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedCorrectionLocallyBounded

/-! Removability of the original reconstructed remainder from the
literal endpoint estimates for the five original Cauchy integrals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Metric Set PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

private theorem norm_at_actualExteriorEndpoint {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (upper : Bool) :
    ‖actualExteriorHolomorphicChart a upper ((a * ρ / 2 : ℝ) : ℂ) + 2 * (a : ℂ)‖ =
      a * ρ := by
  rw [actualExteriorHolomorphicChart, sub_add_cancel, norm_mul, norm_actualExteriorDirection,
    norm_real, Real.norm_eq_abs, abs_of_pos (half_pos (mul_pos h.positiveScale h.positiveRadius))]
  ring

/-- Each finite junction is the saddle point or lies on the exact matching circle. -/
theorem actualDividedJunction_norm_shift_cases {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {p : ℂ} (hp : p ∈ actualDividedJunctions a ρ) :
    p = (a : ℂ) ∨ ‖p + 2 * (a : ℂ)‖ = a * ρ := by
  simp only [actualDividedJunctions, mem_insert_iff, mem_singleton_iff] at hp
  have hR := mul_pos h.positiveScale h.positiveRadius
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · apply Or.inr
    have he : ((a * ρ - 2 * a : ℝ) : ℂ) + 2 * (a : ℂ) = ((a * ρ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [he, norm_real, Real.norm_eq_abs, abs_of_pos hR]
  · apply Or.inr
    have he : ((-2 * a - a * ρ : ℝ) : ℂ) + 2 * (a : ℂ) = -((a * ρ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [he, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos hR]
  · exact Or.inr (norm_at_actualExteriorEndpoint h true)
  · exact Or.inr (norm_at_actualExteriorEndpoint h false)

private theorem actualDividedOffSupport_disjoint_junctions {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) :
    actualDividedOffSupport a ρ ⊆ (actualDividedJunctions a ρ)ᶜ := by
  intro p hp hpJ
  rcases actualDividedJunction_norm_shift_cases h hpJ with rfl | hC
  · exact actualDividedOffSupport_off_saddle hp ⟨0, saddleContour_zero a⟩
  · exact actualDividedOffSupport_off_circle hp (by
      rw [mem_sphere, dist_eq_norm, show p - (-2 * (a : ℂ)) = p + 2 * (a : ℂ) by ring, hC])

theorem tendsto_mul_actualDividedCorrection_at_junction {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x p : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (hp : p ∈ actualDividedJunctions a ρ)
    (i j : Fin 2) :
    Tendsto (fun z : ℂ => (z - p) * actualKapaevDeformedCorrection a ρ x z i j)
      (𝓝[actualDividedOffSupport a ρ] p) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_actualDividedCorrection_bound_on_junction_disk h hx hZero
  have hpB : p ∈ ball (-2 * (a : ℂ)) (4 * a) := by
    rw [mem_ball, dist_eq_norm, show p - (-2 * (a : ℂ)) = p + 2 * (a : ℂ) by ring]
    rcases actualDividedJunction_norm_shift_cases h hp with rfl | hpC
    · rw [show (a : ℂ) + 2 * (a : ℂ) = ((3 * a : ℝ) : ℂ) by push_cast; ring,
        norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) h.positiveScale)]
      linarith [h.positiveScale]
    · rw [hpC]
      have hScale : a * ρ ≤ a := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
      linarith [h.positiveScale]
  have hId : Tendsto (fun z : ℂ => z) (𝓝 p) (𝓝 p) := tendsto_id
  have hZ : Tendsto (fun z : ℂ => z - p) (𝓝 p) (𝓝 0) := by
    simpa only [sub_self] using hId.sub_const p
  have hB : Tendsto (fun z : ℂ => ‖z - p‖ * C) (𝓝[actualDividedOffSupport a ρ] p) (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using
      (hZ.norm.mul_const C).mono_left nhdsWithin_le_nhds
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hB
  have hBall : ∀ᶠ z in 𝓝 p, z ∈ ball (-2 * (a : ℂ)) (4 * a) := isOpen_ball.mem_nhds hpB
  filter_upwards [hBall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzU
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)).trans
      (hC z (ball_subset_closedBall hz) hzU)) (norm_nonneg _)

/-- A component estimate on the original off-contour set suffices to remove
the finite junctions of the actual reconstructed remainder. -/
theorem exists_entire_actualDividedCauchyRemainder {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (i j : Fin 2)
    (hGrowth : ∀ p ∈ actualDividedJunctions a ρ, ∀ k : Fin 5,
      Tendsto (fun z : ℂ => (z - p) * actualDividedCauchyComponent a ρ x i j k z)
        (𝓝[actualDividedOffSupport a ρ] p) (𝓝 0)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      EqOn F (fun z => actualKapaevDeformedCorrection a ρ x z i j -
        actualDividedCauchySum a ρ x i j z) (actualDividedOffSupport a ρ) := by
  let P := actualDividedJunctions a ρ
  let U := actualDividedOffSupport a ρ
  let B (z : ℂ) := actualKapaevDeformedCorrection a ρ x z i j - actualDividedCauchySum a ρ x i j z
  obtain ⟨G, hG, hAgree⟩ := exists_actualDividedCauchyRemainder_analyticOffJunctions h hx hZero i j
  have hUP : U ⊆ Pᶜ := actualDividedOffSupport_disjoint_junctions h
  have hEq : EqOn G B U := fun z hz => hAgree ⟨hUP hz, hz⟩
  have hP : P.Finite := finite_actualDividedJunctions a ρ
  have hBound (p : ℂ) (hp : p ∈ P) :
      Tendsto (fun z : ℂ => (z - p) * G z) (𝓝[≠] p) (𝓝 0) := by
    have hSum : Tendsto (fun z : ℂ => (z - p) * actualDividedCauchySum a ρ x i j z)
        (𝓝[U] p) (𝓝 0) := by
      simpa only [actualDividedCauchySum, Finset.mul_sum, Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ (fun k _ => hGrowth p hp k)
    have hT := (tendsto_mul_actualDividedCorrection_at_junction h hx hZero hp i j).sub hSum
    rw [sub_zero] at hT
    have hT' : Tendsto (fun z : ℂ => (z - p) * G z) (𝓝[U] p) (𝓝 0) := by
      apply hT.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [hEq hz]
      simp only [B, mul_sub]
    have hCont : ContinuousOn (fun z : ℂ => (z - p) * G z) Pᶜ :=
      (continuous_id.sub continuous_const).continuousOn.mul hG.continuousOn
    have hDense := dense_actualDividedOffSupport (ρ := ρ) h.positiveScale
    apply (tendsto_nhdsWithin_of_dense_of_continuousOn hDense hUP hCont hT').mono_left
    apply nhdsWithin_le_iff.mpr
    let V := (P \ {p})ᶜ
    have hpV : p ∈ V := fun hp' => hp'.2 (mem_singleton p)
    have hV : ∀ᶠ z in 𝓝 p, z ∈ V := (hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds hpV
    filter_upwards [hV.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hzV hne
    exact fun hzP => hzV ⟨hzP, hne⟩
  obtain ⟨F, hF, hFG⟩ := exists_entire_eqOn_compl_finite_of_mul_tendsto_zero hP hG hBound
  exact ⟨F, hF, (hFG.mono hUP).trans hEq⟩

end WP.Analysis.PainleveKapaevSaddleActual
