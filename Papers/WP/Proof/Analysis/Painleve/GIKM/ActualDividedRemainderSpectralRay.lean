import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedRemainderNormalization
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSpectralRayGeometry
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicScaledRayNormalization

/-! Bounds for the original entire reconstruction on individually normalized spectral rays. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveKapaevActual PainleveInfinityActual
open PainleveSpectralConeActual PainleveVerticalActual
open scoped Topology Matrix.Norms.Elementwise

private theorem exists_uniform_ray_bound_of_tendsto {G : ℝ → ℂ} (hG : Continuous G) {L : ℂ}
    (hL : Tendsto G atTop (𝓝 L)) : ∃ C : ℝ, ∀ r ≥ (0 : ℝ), ‖G r‖ ≤ C := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hL.norm.eventually_lt_const (lt_add_one ‖L‖))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max 0 T)).exists_bound_of_continuousOn
    hG.continuousOn
  refine ⟨max C (‖L‖ + 1), fun r hr => ?_⟩
  rcases le_or_gt r (max 0 T) with hSmall | hLarge
  · exact (hC r ⟨hr, hSmall⟩).trans (le_max_left _ _)
  · exact ((hT r ((le_max_right _ _).trans hLarge.le)).le).trans (le_max_right _ _)

private theorem eventually_actualDividedSpectralRay_bare_match {a ρ θ : ℝ}
    (h : KapaevMixedContourScale a ρ) (x : ℂ) {k : Fin 5}
    (hSector : ∀ᶠ r : ℝ in atTop, spectralConeRay r θ ∈ kapaevDeformedSpectralSector a k) :
    ∀ᶠ t : ℝ in atTop, let z := spectralConeRay (t ^ 2) θ
      actualKapaevDeformedCorrection a ρ x z * kapaevFiveComponentBareFrame a z =
        upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3) *
          actualCyclicUpperFrame (kapaevDeformedFrameIndex k) x z := by
  have hP : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hP.eventually hSector, hP.eventually_ge_atTop (a * ρ + 2 * a)] with t ht hT
  let z := spectralConeRay (t ^ 2) θ
  have hN := norm_sub_norm_le z (-(2 * (a : ℂ)))
  rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_ofNat, norm_real,
    Real.norm_eq_abs, abs_of_pos h.positiveScale, spectralConeRay_norm (sq_nonneg t)] at hN
  have hs : a * ρ ≤ ‖z + 2 * (a : ℂ)‖ := by linarith
  have hZ : z + 2 * (a : ℂ) ≠ 0 :=
    norm_pos_iff.mp ((mul_pos h.positiveScale h.positiveRadius).trans_le hs)
  have hDet := kapaevFiveComponentBareFrame_det hZ
  dsimp only
  rw [actualKapaevDeformedCorrection, kapaevFiveComponentParametrix_eq_bare hs, mul_assoc, neg_mul,
    Matrix.adjugate_mul, hDet, neg_one_smul, neg_neg, mul_one,
    actualDeformedSpectralFrame_eq h.positiveScale x ht]

/-- The genuine original entire remainder is bounded along a physical ray
whose selected original outer Lax frame has a finite first coefficient. -/
theorem exists_bound_actualDividedRemainder_on_normalized_ray {a ρ θ : ℝ}
    (h : KapaevMixedContourScale a ρ) (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) (i j : Fin 2)
    {F : ℂ → ℂ} (hF : Continuous F)
    (hAgree : EqOn F (fun z => actualKapaevDeformedCorrection a ρ (-6 * (a : ℂ) ^ 2) z i j -
      actualDividedCauchySum a ρ (-6 * (a : ℂ) ^ 2) i j z) (actualDividedOffSupport a ρ))
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) {k : Fin 5}
    (hSector : ∀ᶠ r : ℝ in atTop, spectralConeRay r θ ∈ kapaevDeformedSpectralSector a k)
    {d : ℝ} (hd : 0 < d)
    (hGeometry : ∀ᶠ r : ℝ in atTop, spectralConeRay r θ ∈ actualDividedOffSupport a ρ ∧
      ∀ l : Fin 5, ∀ w ∈ actualDividedComponentSupport a ρ l, d * r ≤ ‖w - spectralConeRay r θ‖)
    {D : Mat2}
    (hFirst : Tendsto (fun t : ℝ => let z := spectralConeRay (t ^ 2) θ
      let x : ℂ := -6 * (a : ℂ) ^ 2
      branchRoot z • (branchGaugeInv z * actualCyclicUpperFrame (kapaevDeformedFrameIndex k) x z *
        phaseDiagonal (-infinityTheta x z) - 1)) atTop (𝓝 D)) :
    ∃ C : ℝ, ∀ r ≥ (0 : ℝ), ‖F (spectralConeRay r θ)‖ ≤ C := by
  let x : ℂ := -6 * (a : ℂ) ^ 2
  let z (t : ℝ) := spectralConeRay (t ^ 2) θ
  have hP : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  obtain ⟨L, hL⟩ := exists_tendsto_actualDividedCorrection_of_first_ray_coefficient hθ
    (eventually_actualDividedSpectralRay_bare_match h x hSector) hFirst
  have hEntry : Continuous (fun M : Mat2 => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hE := hEntry.continuousAt.tendsto.comp hL
  have hC := (tendsto_actualDividedCauchySum_spectralRay h hx hZero i j hd
    (hGeometry.mono fun _ hr => hr.2)).comp hP
  have hFC : Tendsto (fun t => F (z t)) atTop (𝓝 (L i j)) := by
    have ht := hE.sub hC
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [(hP.eventually hGeometry)] with t ht
    exact (hAgree ht.1).symm
  have hG : Continuous (fun t => F (z t)) := by
    apply hF.comp
    dsimp only [z, spectralConeRay]
    fun_prop
  obtain ⟨C, hB⟩ := exists_uniform_ray_bound_of_tendsto hG hFC
  refine ⟨C, fun r hr => ?_⟩
  simpa only [z, Real.sq_sqrt hr] using hB (Real.sqrt r) (Real.sqrt_nonneg r)

/-- The original cyclic upper member has its first coefficient after both
the angular lift and the physical frame index are applied. -/
theorem exists_actualCyclicUpperFrame_first_coefficient {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (m : ℤ) {θ α : ℝ}
    (hθ : θ ∈ Icc (Real.pi / 20) (2 * Real.pi / 5 - Real.pi / 20))
    (hα : α ∈ Ioc (-Real.pi) Real.pi) (hEq : α = θ + kapaevSpectralAngle (-m)) :
    ∃ D : Mat2, Tendsto (fun t : ℝ => let z := spectralConeRay (t ^ 2) α
      branchRoot z • (branchGaugeInv z * actualCyclicUpperFrame m x z *
        phaseDiagonal (-infinityTheta x z) - 1)) atTop (𝓝 D) := by
  have hx' := actualKapaevRegularSet_inverse_rotation hx m
  have hd : 0 < Real.pi / 20 := by positivity
  have hδ : Real.pi / 20 < Real.pi / 5 := by linarith [Real.pi_pos]
  have hθ' : θ ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  subst α
  have hn := tendsto_original_normalized_scaled hx' hd hδ hθ
  exact ⟨_, tendsto_rotateActualEntireFrame_scaled_ray (-m) x hθ' hα hn⟩

/-- With its original identity jump, the frame zero has the lower normalization
on the positive-distance rays below its reference sector boundary. -/
theorem exists_actualCyclicUpperFrame_zero_lower_first_coefficient {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1) {θ : ℝ}
    (hθ : θ ∈ Icc (Real.pi / 20) (2 * Real.pi / 5 - Real.pi / 20)) :
    ∃ D : Mat2, Tendsto (fun t : ℝ => let z := spectralConeRay (t ^ 2) (-θ)
      branchRoot z • (branchGaugeInv z * actualCyclicUpperFrame 0 x z *
        phaseDiagonal (-infinityTheta x z) - 1)) atTop (𝓝 D) := by
  have hx' := actualKapaevRegularSet_inverse_rotation hx (0 : ℤ)
  have hd : 0 < Real.pi / 20 := by positivity
  have hδ : Real.pi / 20 < Real.pi / 5 := by linarith [Real.pi_pos]
  have hθ' : -θ ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1, Real.pi_pos]⟩
  have hShift : kapaevSpectralAngle (-(0 : ℤ)) = 0 := by simp [kapaevSpectralAngle]
  have hα : -θ + kapaevSpectralAngle (-(0 : ℤ)) ∈ Ioc (-Real.pi) Real.pi := by
    simpa only [hShift, add_zero] using hθ'
  have hn := tendsto_original_lower_normalized_scaled hx' hd hδ hθ
  have ht := tendsto_rotateActualEntireFrame_scaled_ray (-(0 : ℤ)) x hθ' hα hn
  have hU (z : ℂ) : actualCyclicUpperFrame 0 x z =
      rotateActualEntireFrame (-(0 : ℤ))
        (PainleveLowerActual.actualLowerEntireMatrix 0 (kapaevRotation (-(0 : ℤ)) * x)) z := by
    rw [actualCyclicUpperFrame_eq_lower_mul_jump, hZero, mul_one]
    rfl
  exact ⟨_, by simpa only [hShift, add_zero, ← hU] using ht⟩

end WP.Analysis.PainleveKapaevSaddleActual
