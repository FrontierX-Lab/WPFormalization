import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevDividedSaddleJump
import Papers.WP.Proof.Analysis.Painleve.GIKM.CircleCauchySubtraction

/-! Full matching-circle Cauchy subtraction for the original divided Lax frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open AddCircle Complex Filter Matrix MeasureTheory Metric Set ActualAiry
open PainleveKapaevActual PainleveCauchyActual
open scoped Topology Matrix.Norms.Elementwise

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle

/-- The physical translation gives the original matching-circle displacement. -/
theorem matchingCircle_shift (a R : ℝ) (t : AddCircle (1 : ℝ)) :
    kapaevMatchingCircle a R t + 2 * (a : ℂ) = kapaevMatchingCircleDisplacement R t := by
  unfold kapaevMatchingCircle circleCauchyPoint kapaevMatchingCircleDisplacement
  ring

/-- The original counterclockwise additive jump is the inner trace times identity
minus the straight inner-to-outer matching matrix. -/
def actualDividedCircleAdditiveJump (a ρ : ℝ) (x : ℂ) (i j : Fin 2)
    (t : AddCircle (1 : ℝ)) : ℂ :=
  (actualDividedAiryBranch a x 0 (kapaevMatchingCircle a (a * ρ) t) *
    (1 - kapaevStraightAiryMatch a (kapaevMatchingCircleDisplacement (a * ρ) t))) i j

theorem memLp_actualDividedCircleAdditiveJump {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (i j : Fin 2) : MemLp (actualDividedCircleAdditiveJump a ρ x i j) 2 angularMeasure := by
  let R := a * ρ
  let γ := kapaevMatchingCircle a R
  let u := kapaevMatchingCircleDisplacement R
  let F (t : AddCircle (1 : ℝ)) := actualDividedAiryBranch a x 0 (γ t)
  let M (t : AddCircle (1 : ℝ)) := kapaevStraightAiryMatch a (u t)
  have hR := mul_pos h.positiveScale h.positiveRadius
  have hScale : R ≤ a := by
    simpa only [R, mul_one] using mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
  have hU : Continuous u := continuous_const.mul (map_continuous _)
  have hγ : Continuous γ := continuous_const.add hU
  have hUnorm (t : AddCircle (1 : ℝ)) : ‖u t‖ = R :=
    norm_kapaevMatchingCircleDisplacement hR.le t
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have h5 : ‖γ t + 2 * (a : ℂ)‖ < 5 * a := by
      rw [matchingCircle_shift, hUnorm]
      linarith [h.positiveScale]
    exact (actualDividedAiryBranch_analyticAt h.positiveScale hx 0 h5).continuousAt.comp
      hγ.continuousAt
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨C, _, hC⟩ := exists_norm_kapaevStraightAiryMatch_sub_one_le
  have hMB : ∀ᵐ t ∂angularMeasure, ‖1 - M t‖ ≤ C / R := by
    filter_upwards [ae_kapaevMatchingCircleDisplacement_sector h.positiveScale hR,
      ae_kapaevMatchingCircleDisplacement_straight_sector hR] with t ht ht'
    rw [norm_sub_rev]
    exact (hC h.large ht.1 (by rw [hUnorm]; exact h.physicalRadius)
      ((hUnorm t).trans_le hScale) ht' ht.2).trans_eq (by rw [hUnorm])
  have hFm (k l : Fin 2) : Measurable (fun t => F t k l) :=
    ((continuous_apply l).comp ((continuous_apply k).comp hF)).measurable
  have hMm (k l : Fin 2) : Measurable (fun t => M t k l) :=
    (measurable_kapaevStraightAiryMatch_entry h.positiveScale k l).comp hU.measurable
  have hEntry : Measurable (fun t => (F t * (1 - M t)) i j) := by
    simp only [Matrix.mul_apply, Matrix.sub_apply]
    fun_prop
  refine MemLp.of_bound hEntry.aestronglyMeasurable (2 * B * (C / R)) ?_
  filter_upwards [hMB] with t ht
  have htB : ‖F t‖ ≤ B := hB t (mem_univ t)
  have hB₀ := (norm_nonneg _).trans htB
  change ‖(F t * (1 - M t)) i j‖ ≤ 2 * B * (C / R)
  calc
    _ ≤ ‖F t * (1 - M t)‖ := (norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)
    _ ≤ 2 * ‖F t‖ * ‖1 - M t‖ := mat2_norm_mul_le _ _
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left htB (by norm_num)) ht (norm_nonneg _)
      (mul_nonneg (by norm_num) hB₀)

theorem integrable_actualDividedCircleAdditiveJump {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (i j : Fin 2) : Integrable (actualDividedCircleAdditiveJump a ρ x i j) angularMeasure :=
  memLp_one_iff_integrable.mp ((memLp_actualDividedCircleAdditiveJump h hx i j).mono_exponent
    (by norm_num))

/-- The full matching-circle term in the exact original contour orientation. -/
def actualDividedCircleCauchy (a ρ : ℝ) (x : ℂ) (i j : Fin 2) (z : ℂ) : ℂ :=
  physicalCircleCauchy (-2 * (a : ℂ)) (a * ρ) (actualDividedCircleAdditiveJump a ρ x i j) z

/-- Removing the full matching-circle integral leaves a common analytic germ in the
physical spectral variable at every nontangential, nonjunction point of that circle. -/
theorem actual_divided_circle_ambient_subtraction_germ {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x p : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (hp : ‖p + 2 * (a : ℂ)‖ = a * ρ)
    (hSlit : p + 2 * (a : ℂ) ∈ slitPlane) (k : Fin 4)
    (hk : p + 2 * (a : ℂ) ∈ airyCone k) (i j : Fin 2) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E p ∧ ∀ᶠ z in 𝓝 p, ‖z + 2 * (a : ℂ)‖ ≠ a * ρ →
      actualKapaevDeformedCorrection a ρ x z i j - actualDividedCircleCauchy a ρ x i j z = E z := by
    let A (z : ℂ) := actualDividedAiryBranch a x 0 z i j
    let m := kapaevDeformedFrameIndex (spectralSector_of_airyCone k)
    let B (z : ℂ) := actualDividedSaddleBranch a x m z i j
    have hR := mul_pos h.positiveScale h.positiveRadius
    have hScale : a * ρ ≤ a := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
    have h5 : ‖p + 2 * (a : ℂ)‖ < 5 * a := by
      rw [hp]
      linarith [h.positiveScale]
    have hP : p.re < a := by
      have hP := re_le_norm (p + 2 * (a : ℂ))
      simp [add_re, mul_re, hp] at hP
      linarith [h.positiveScale]
    have hA : AnalyticAt ℂ A p := analyticAt_pi_iff.mp
      (analyticAt_pi_iff.mp (actualDividedAiryBranch_analyticAt h.positiveScale hx 0 h5) i) j
    have hB : AnalyticAt ℂ B p := analyticAt_pi_iff.mp
      (analyticAt_pi_iff.mp (actualDividedSaddleBranch_analyticAt hx m hSlit) i) j
    have hShift : Continuous (fun z : ℂ => z + 2 * (a : ℂ)) := continuous_id.add continuous_const
    have hNearSlit : ∀ᶠ z in 𝓝 p, z + 2 * (a : ℂ) ∈ slitPlane :=
      hShift.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hSlit)
    have hNearCone : ∀ᶠ z in 𝓝 p, z + 2 * (a : ℂ) ∈ airyCone k :=
      hShift.continuousAt.preimage_mem_nhds ((airyCone_isOpen k).mem_nhds hk)
    have hNear : ∀ᶠ z in 𝓝 p, z.re < a ∧ ‖z + 2 * (a : ℂ)‖ < 5 * a ∧
        z + 2 * (a : ℂ) ∈ slitPlane ∧ z + 2 * (a : ℂ) ∈ airyCone k :=
      (continuous_re.continuousAt.eventually_lt_const hP).and
        ((hShift.norm.continuousAt.eventually_lt_const h5).and (hNearSlit.and hNearCone))
    obtain ⟨r, hr, hG⟩ := eventually_nhds_iff_ball.mp hNear
    have hTrace : ∀ᵐ t ∂angularMeasure, kapaevMatchingCircle a (a * ρ) t ∈ ball p r →
        actualDividedCircleAdditiveJump a ρ x i j t =
          A (kapaevMatchingCircle a (a * ρ) t) - B (kapaevMatchingCircle a (a * ρ) t) := by
      refine .of_forall fun t ht => ?_
      let z := kapaevMatchingCircle a (a * ρ) t
      obtain ⟨_, hSize, hS, hK⟩ := hG z ht
      have hMatch := actualDividedCircle_outer_eq_inner_mul h.positiveScale hx hZero hS hSize k hK
      change _ = actualDividedAiryBranch a x 0 z i j - actualDividedSaddleBranch a x m z i j
      rw [show m = kapaevDeformedFrameIndex (spectralSector_of_airyCone k) from rfl, hMatch,
        ← Matrix.sub_apply, ← mul_one_sub]
      simp only [actualDividedCircleAdditiveJump, z, matchingCircle_shift]
    obtain ⟨E, hE, hC⟩ := physicalCircleCauchy_subtraction_germ hR
      (integrable_actualDividedCircleAdditiveJump h hx i j) hA hB hr hTrace
    refine ⟨E, hE, ?_⟩
    filter_upwards [hNear, hC] with z hz hZ hOff
    have hDiff : z - (-2 * (a : ℂ)) = z + 2 * (a : ℂ) := by ring
    rcases lt_or_gt_of_ne hOff with hL | hOuter
    · rw [actualDividedCircle_eq_inner_on_cone h hx hZero hz.1 hL k hz.2.2.2]
      exact hZ.1 (by rw [hDiff]; exact hL)
    · rw [actualKapaevDeformedCorrection, kapaevFiveComponentParametrix_eq_bare hOuter.le,
        actualDeformedSpectralFrame_eq h.positiveScale x
          (mem_spectralSector_of_airyCone h.positiveScale hz.1 k hz.2.2.2)]
      exact hZ.2 (by rw [hDiff]; exact hOuter)

end WP.Analysis.PainleveKapaevSaddleActual
